#!/usr/bin/env python3
"""verify.py -- one-command check of the LocalAlgebraRank package (Windows, macOS, Linux).

  python verify.py               all checks; success ends with BAD=0 and EXIT=0
  python verify.py --force-fail  plant faults one at a time; EXIT=1 if every fault is caught,
                                 EXIT=3 if one is missed, EXIT=2 if the honest controls fail

Steps of the normal run (all output is ASCII):
   1. files       required files and their number, toolchain pin, lakefile (no dependencies, options),
                  .gitattributes, CITATION.cff
   2. hashes      every file against SHA256SUMS.txt (.lake/ and lake-manifest.json ignored)
   3. clean       text hygiene of every file: UTF-8 without byte order mark, one line-ending style,
                  no control or invisible format characters, non-ASCII characters only from the
                  Unicode blocks of mathematical text, ASCII-only file names and configuration files
   4. static      Lean sources: no sorry/axiom/native_decide/unsafe/..., imports only inside the
                  package, set_option only from a fixed list
   5. python      standard library only, FloatOps=0; check/integer_check.py: BAD=0, EXIT=0
   6. docs        README.md and PROOFS.md each carry the measured numbers below and name every public
                  theorem; the theorem order is the same in PublicTheorem.lean, README.md, PROOFS.md,
                  STATEMENTS.txt and the list PUBLIC below
   7. build       serial `lake build +Module:olean`, one module at a time in import order;
                  the lakefile sets -j1, autoImplicit=false and warningAsError=true
   8. axioms      `#print axioms` of every public theorem: no axioms
   9. scan        tools/AxiomScan.lean: every declaration of the package traced directly; 0 axioms
  10. statements  tools/Statements.lean output equals STATEMENTS.txt; every definition used by a
                  public statement is in LocalAlgebraRank/PublicTheorem.lean
  11. export      leanexport of the whole package (if installed)
  12. leanchecker leanchecker --from-export (if installed; otherwise an explicit WARNING)
  13. nanoda      nanoda_bin with permitted_axioms [] (if installed; otherwise an explicit WARNING)

Tools are looked up in the active toolchain's bin folder (`lean --print-prefix`) and on PATH;
the environment variables LEANEXPORT, LEANCHECKER, NANODA may point to them explicitly.
"""
import ast
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import traceback

ROOT = os.path.dirname(os.path.abspath(__file__))
PKG = 'LocalAlgebraRank'
PUBLIC_MODULE = 'LocalAlgebraRank.PublicTheorem'
TOOLCHAIN = 'leanprover/lean4:v4.37.1'
LEAN_VERSION = '4.37.1'

PUBLIC = ['j2_lower', 'j2_upper', 'j2_exact', 'j2_exact_s3', 'j42_upper13', 'j42_no12', 'j42_f2_lower',
          'j42_f2_exact_13', 'lemma3', 'j43_lower_14', 'j43_upper_char_ne2', 'j43_exact_14', 'j44_lower_16',
          'j44_upper_char_ne2', 'j44_exact_16', 'j43_char2_sq_collapse', 'j44_char2_sq_collapse', 'mulJK_comm',
          'mulJK_assoc', 'mulJK_one', 'mulJK_two', 'j_peel_s', 'j_peel_k', 'j_excess_mono',
          'jsk_lower_all_fields', 'jsk_lower_as', 'j22_f5_exact_7', 'j22_ge8_fails_F5', 'f2_j33_no12',
          'f2_j33_lower', 'f2_below_threshold_all', 'f4_j33_exact_12', 'peel_s_needs_pos', 'two_ne_zero_F5',
          'two_ne_zero_F7', 'j43_exact_F5', 'j44_exact_F7']
PUBLIC_NAMES = [PKG + '.' + n for n in PUBLIC]

# measured values (README.md and PROOFS.md state the same numbers)
SCAN_PINS = {'modules': 86, 'decls': 5590, 'theorems': 3611, 'aux': 54, 'reach': 6511, 'axioms': 0, 'tops': 406,
             'bad': 0}
STMT_PINS = {'definitions': 71, 'def': 67, 'inductive': 4, 'theorems': 37, 'outside': 0}
NANODA_DECLS = 6597
CHECKER_CHECKS = 11024
LISTED_FILES = 100      # files listed in SHA256SUMS.txt (every file except SHA256SUMS.txt itself)

REQUIRED = ['README.md', 'PROOFS.md', 'LICENSE', 'lean-toolchain', '.gitattributes', 'lakefile.toml',
            'LocalAlgebraRank.lean', 'LocalAlgebraRank/PublicTheorem.lean', 'STATEMENTS.txt', 'SHA256SUMS.txt',
            'verify.py', 'CITATION.cff', 'check/integer_check.py', 'check/witness_j43_f5_r14.json',
            'check/witness_j44_f7_r16.json', 'tools/AxiomScan.lean', 'tools/Statements.lean']
LAKEFILE = '''name = "local-algebra-rank"
version = "1.0.0"
defaultTargets = ["LocalAlgebraRank"]
moreLeanArgs = ["-j1"]
leanOptions = {autoImplicit = false, warningAsError = true}

[[lean_lib]]
name = "LocalAlgebraRank"
roots = ["LocalAlgebraRank"]
globs = ["LocalAlgebraRank", "LocalAlgebraRank.+"]
'''
CITATION_LINES = ['cff-version: 1.2.0', 'type: software', 'version: "1.0.1"', 'date-released: 2026-12-26',
                  'license: MIT', '  - name: "K\u039bRMA Research"', '    email: KARMA082@proton.me']
IGNORED_TOP = {'.git', '.lake', 'lake-manifest.json'}
IGNORED_ANY = {'__pycache__'}

# words that must not occur in Lean code (comments and strings removed first)
FORBIDDEN = re.compile(r'\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|partial|opaque|extern|implemented_by'
                       r'|csimp|unsafeCast|lcProof|elab|elab_rules|run_cmd|run_tac|run_meta|run_elab|initialize'
                       r'|addDecl|decreasing_by|termination_by|Classical|propext|funext|Quot|Quotient'
                       r'|ofReduceBool|ofReduceNat|trustCompiler|skipKernelTC|debug)\b|#\w+')
MACRO_WORDS = re.compile(r'\b(macro|macro_rules|syntax|notation|infix|infixl|infixr|prefix|postfix)\b')
MACRO_MODULES = {'LocalAlgebraRank.Foundations.Arith', 'LocalAlgebraRank.Foundations.Ring',
                 'LocalAlgebraRank.Foundations.Vec'}
OPTIONS = {'genInjectivity false', 'genCtorIdx false', 'linter.unusedSectionVars false',
           'linter.unusedVariables false', 'maxHeartbeats 0', 'maxHeartbeats 1000000',
           'synthInstance.maxHeartbeats 0', 'synthInstance.maxSize 1024', 'synthInstance.maxSize 8192'}
# opaque constants of Lean's core library reached only from the expansion functions of the three
# tactic macros (`ring`, `lin`, `nring`); they are not axioms and no theorem depends on them
CORE_OPAQUE = {'Lean.Macro.MethodsRefPointed', 'Lean.Syntax.getHeadInfo?', 'Lean.Syntax.getTailPos?'}
STANDARD = set('ast hashlib json os re shutil subprocess sys tempfile time traceback'.split())

# text hygiene (step 3).  Besides printable ASCII and the line feed, only characters of these Unicode
# blocks may occur: Latin-1 letters and signs (without the soft hyphen), combining marks, Greek, Latin
# extended additional, punctuation (without the zero-width, bidirectional and line-separator characters),
# super- and subscripts, letterlike symbols, arrows, mathematical operators, technical and geometric
# symbols, mathematical alphanumerics.
ALLOWED = [(0x00A1, 0x00AC), (0x00AE, 0x00FF), (0x0300, 0x036F), (0x0370, 0x03FF), (0x1E00, 0x1EFF),
           (0x2010, 0x2027), (0x2030, 0x205E), (0x2070, 0x209F), (0x2100, 0x214F), (0x2190, 0x23FF),
           (0x25A0, 0x25FF), (0x27C0, 0x27FF), (0x2900, 0x2AFF), (0x1D400, 0x1D7FF)]
DISALLOWED = re.compile('[^\n\x20-\x7e' + ''.join('\\U%08x-\\U%08x' % r for r in ALLOWED) + ']')
NOT_ASCII = re.compile('[^\n\x20-\x7e]')
ASCII_ONLY = {'verify.py', 'lakefile.toml', 'lean-toolchain', '.gitattributes', 'SHA256SUMS.txt'}
FILE_NAME = re.compile(r'^[A-Za-z0-9_.-]+(/[A-Za-z0-9_.-]+)*$')
DIAGNOSTIC = re.compile(r'(?im)(?:^|:\d+:\d+:\s*)(warning|error):')


class Fail(Exception):
    pass


def need(ok, why):
    if not ok:
        raise Fail(why)


def say(text):
    sys.stdout.write(str(text).encode('ascii', 'backslashreplace').decode('ascii') + '\n')
    sys.stdout.flush()


def short(text, width=300):
    return ' '.join(str(text).split())[:width] or '(no output)'


def seconds():
    return time.monotonic_ns() // 1000000000


def run(cmd, cwd=ROOT, limit=3600, out=None, extra=None):
    env = dict(os.environ)
    env['LEAN_ABORT_ON_PANIC'] = '1'
    env['PYTHONDONTWRITEBYTECODE'] = '1'
    env.update(extra or {})
    try:
        if out is not None:
            with open(out, 'wb') as sink:
                p = subprocess.run(cmd, cwd=cwd, env=env, stdout=sink, stderr=subprocess.PIPE, timeout=limit,
                                   encoding='utf-8', errors='replace')
        else:
            p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               timeout=limit, encoding='utf-8', errors='replace')
    except subprocess.TimeoutExpired:
        raise Fail('did not finish within %d s: %s' % (limit, os.path.basename(cmd[0])))
    except OSError as e:
        raise Fail('cannot start %s: %s' % (cmd[0], e))
    return p.returncode, p.stdout or '', p.stderr or ''


# ---------------------------------------------------------------- files

def rel(path, base=ROOT):
    return os.path.relpath(path, base).replace(os.sep, '/')


def tree(base=ROOT):
    """All package files (relative path -> bytes), without .lake/, lake-manifest.json, __pycache__."""
    files = {}
    for dirpath, dirnames, filenames in os.walk(base):
        r = rel(dirpath, base)
        if r == '.':
            dirnames[:] = [d for d in dirnames if d not in IGNORED_TOP and d not in IGNORED_ANY]
            filenames = [f for f in filenames if f not in IGNORED_TOP]
        else:
            dirnames[:] = [d for d in dirnames if d not in IGNORED_ANY]
        dirnames.sort()
        for f in sorted(filenames):
            path = os.path.join(dirpath, f)
            with open(path, 'rb') as h:
                files[rel(path, base)] = h.read()
    return files


def text_of(data):
    return data.replace(b'\r\n', b'\n').decode('utf-8')


def check_files(files):
    missing = [f for f in REQUIRED if f not in files]
    need(not missing, 'missing files: %s' % ', '.join(missing))
    need(text_of(files['lean-toolchain']).strip() == TOOLCHAIN, 'lean-toolchain is not %s' % TOOLCHAIN)
    need(text_of(files['.gitattributes']).strip() == '* -text', '.gitattributes is not "* -text"')
    need(text_of(files['lakefile.toml']) == LAKEFILE, 'lakefile.toml differs from the expected text')
    need(text_of(files['LICENSE']).startswith('MIT License'), 'LICENSE is not the MIT license')
    cff = text_of(files['CITATION.cff']).splitlines()
    lost = [ln.strip() for ln in CITATION_LINES if ln not in cff]
    need(not lost and any(ln.startswith('title: ') for ln in cff), 'CITATION.cff lacks: %s' % ', '.join(lost or ['title']))
    need(len(files) == LISTED_FILES + 1, '%d files found, expected %d' % (len(files), LISTED_FILES + 1))
    lean = [f for f in files if f.endswith('.lean')]
    return ('%d files (%d Lean), toolchain %s, lakefile without dependencies, CITATION.cff (MIT, 2026-12-26)'
            % (len(files), len(lean), TOOLCHAIN))


def check_hashes(files):
    pins = {}
    for line in text_of(files['SHA256SUMS.txt']).splitlines():
        m = re.match(r'^([0-9a-f]{64})  (\S+)$', line)
        need(m is not None, 'SHA256SUMS.txt: bad line %r' % line[:80])
        pins[m.group(2)] = m.group(1)
    listed = set(pins)
    present = set(files) - {'SHA256SUMS.txt'}
    need(listed == present, 'file list differs from SHA256SUMS.txt: extra %s, missing %s'
         % (sorted(present - listed)[:5], sorted(listed - present)[:5]))
    need(len(listed) == LISTED_FILES, 'SHA256SUMS.txt lists %d files, expected %d' % (len(listed), LISTED_FILES))
    crlf = 0
    for f in sorted(present):
        raw = files[f]
        if hashlib.sha256(raw).hexdigest() == pins[f]:
            continue
        lf = raw.replace(b'\r\n', b'\n')
        need(lf != raw and hashlib.sha256(lf).hexdigest() == pins[f], '%s: SHA-256 differs from SHA256SUMS.txt' % f)
        crlf += 1
    extra = ' (%d of them only after CRLF -> LF)' % crlf if crlf else ''
    return '%d files match SHA256SUMS.txt%s' % (len(present), extra)


def check_clean(files):
    ascii_only = 0
    for f in sorted(files):
        need(FILE_NAME.match(f) is not None, '%r: file name outside [A-Za-z0-9_.-]' % f)
        raw = files[f]
        need(not raw.startswith(b'\xef\xbb\xbf'), '%s: byte order mark' % f)
        try:
            text = raw.decode('utf-8')
        except UnicodeDecodeError as e:
            raise Fail('%s: not UTF-8 text (byte %d)' % (f, e.start))
        need(text.endswith('\n'), '%s: does not end with a line break' % f)
        if '\r' in text:
            need(text.count('\r') == text.count('\r\n') == text.count('\n'), '%s: mixed line endings or bare CR' % f)
            text = text.replace('\r\n', '\n')
        m = DISALLOWED.search(text)
        if m is not None:
            code = ord(m.group())
            kind = 'control character' if code < 0x20 or 0x7f <= code < 0xa0 else 'character outside the allowed blocks'
            raise Fail('%s:%d: %s U+%04X' % (f, text.count('\n', 0, m.start()) + 1, kind, code))
        if f in ASCII_ONLY or f.endswith('.json'):
            m = NOT_ASCII.search(text)
            need(m is None, '%s: non-ASCII character in an ASCII-only file (U+%04X)' % (f, ord(m.group()) if m else 0))
            ascii_only += 1
    return ('%d files: UTF-8 without byte order mark, one line-ending style, no control or invisible characters, '
            'non-ASCII only from %d Unicode ranges of mathematical text, ASCII file names, %d ASCII-only files'
            % (len(files), len(ALLOWED), ascii_only))


# ---------------------------------------------------------------- Lean sources

def strip(text):
    """Remove comments (nested) and string literals."""
    out, depth, i = [], 0, 0
    string = re.compile(r'"(\\.|[^"\\])*"', re.S)
    while i < len(text):
        if text.startswith('/-', i):
            depth, i = depth + 1, i + 2
        elif depth:
            closed = text.startswith('-/', i)
            depth, i = depth - closed, i + 1 + closed
        elif text.startswith('--', i):
            j = text.find('\n', i)
            i = len(text) if j < 0 else j
        elif text[i] == '"':
            m = string.match(text, i)
            need(m is not None, 'unterminated string literal')
            i = m.end()
        else:
            out.append(text[i])
            i += 1
    need(depth == 0, 'unterminated comment')
    return ''.join(out)


def lean_modules(files):
    mods = {}
    for f in files:
        if f.endswith('.lean') and (f == PKG + '.lean' or f.startswith(PKG + '/')):
            mods[f[:-5].replace('/', '.')] = text_of(files[f])
    return mods


def imports_of(code):
    return re.findall(r'^\s*import\s+(\S+)\s*$', code, re.M)


def topo(mods):
    order, state = [], {}

    def visit(m, trail):
        if state.get(m) == 2:
            return
        need(state.get(m) != 1, 'import cycle: %s' % ' -> '.join(trail + [m]))
        state[m] = 1
        for d in imports_of(strip(mods[m])):
            need(d in mods, '%s: import %s is not a module of the package' % (m, d))
            visit(d, trail + [m])
        state[m] = 2
        order.append(m)
    for m in sorted(mods):
        visit(m, [])
    return order


def check_static(files):
    mods = lean_modules(files)
    need(PKG in mods and PUBLIC_MODULE in mods, 'root module or public module missing')
    kernel = 0
    for name in sorted(mods):
        code = strip(mods[name])
        word = FORBIDDEN.search(code)
        need(word is None, '%s: forbidden word %s' % (name, word.group() if word else ''))
        if name not in MACRO_MODULES:
            word = MACRO_WORDS.search(code)
            need(word is None, '%s: forbidden word %s' % (name, word.group() if word else ''))
        for option in re.findall(r'set_option\s+(\S+\s+\S+)', code):
            need(option in OPTIONS, '%s: option not allowed: %s' % (name, option))
        for target in imports_of(code):
            need(target.startswith(PKG + '.') and target in mods, '%s: import outside the package: %s' % (name, target))
        kernel += len(re.findall(r'\bdecide \+kernel\b', code))
    order = topo(mods)
    reached, stack = set(), [PKG]
    while stack:
        m = stack.pop()
        if m not in reached:
            reached.add(m)
            stack += imports_of(strip(mods[m]))
    need(reached == set(mods), 'modules not imported by the root: %s' % sorted(set(mods) - reached)[:5])
    return ('%d modules, no forbidden words, imports only inside the package, options from a list of %d, '
            '%d kernel computations `decide +kernel`' % (len(order), len(OPTIONS), kernel))


# ---------------------------------------------------------------- Python

def float_ops(source):
    found = []
    kinds = ('fl' + 'oat', 'com' + 'plex')
    for node in ast.walk(ast.parse(source)):
        if (isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div)
                or isinstance(node, ast.Constant) and type(node.value).__name__ in kinds
                or isinstance(node, ast.Name) and node.id in kinds):
            found.append(node.lineno)
    return found


def check_python(files):
    py = {f: text_of(d) for f, d in files.items() if f.endswith('.py')}
    total = 0
    for f in sorted(py):
        for node in ast.walk(ast.parse(py[f])):
            names = [a.name for a in node.names] if isinstance(node, ast.Import) else \
                [node.module or ''] if isinstance(node, ast.ImportFrom) else []
            for name in names:
                need(name.split('.')[0] in STANDARD, '%s: non-standard import %s' % (f, name))
        lines = float_ops(py[f])
        need(not lines, '%s: floating-point operations at lines %s' % (f, lines[:5]))
        total += len(lines)
    return '%d Python files, standard library only, FloatOps=%d' % (len(py), total)


def checker(plant=None):
    cmd = [sys.executable, '-I', '-B', os.path.join('check', 'integer_check.py')]
    if plant:
        cmd += ['--plant', plant]
    code, out, err = run(cmd, limit=3600)
    return code, out, err


def check_checker():
    code, out, err = checker()
    need(code == 0 and 'BAD=0' in out and 'FloatOps=0' in out and 'EXIT=0' in out,
         'integer checker failed: ' + short(err or out[-600:]))
    m = re.search(r'^CHECKS=(\d+)$', out, re.M)
    need(m is not None and int(m.group(1)) == CHECKER_CHECKS, 'integer checker: CHECKS differs from %d' % CHECKER_CHECKS)
    return 'check/integer_check.py: %d rows, CHECKS=%d, BAD=0, FloatOps=0, EXIT=0' % (
        len(re.findall(r'^[A-I] ', out, re.M)), CHECKER_CHECKS)


def has(text, word):
    """`word` occurs in `text`; a word that starts or ends with a digit must not touch further digits."""
    left = r'(?<![0-9])(?<![0-9][,.])' if word[:1].isdigit() else ''
    right = r'(?![0-9])(?![,.][0-9])' if word[-1:].isdigit() else ''
    return re.search(left + re.escape(word) + right, text) is not None


def table_names(text, heading):
    """Theorem names in the first column of the table under the first heading starting with `heading`."""
    i = text.find('\n' + heading)
    if i < 0:
        return []
    j = text.find('\n## ', i + 1)
    part = text[i:j if j > 0 else len(text)]
    return re.findall(r'^\| `([A-Za-z0-9_]+)` \|', part, re.M)


def check_docs(files):
    readme, proofs = text_of(files['README.md']), text_of(files['PROOFS.md'])
    pins = ['{:,}'.format(SCAN_PINS['decls']), '{:,}'.format(SCAN_PINS['theorems']), '{:,}'.format(NANODA_DECLS),
            '{:,}'.format(CHECKER_CHECKS), '%d definitions' % STMT_PINS['definitions'],
            '%d public' % STMT_PINS['theorems']]
    each = pins + ['KARMA082@proton.me', '2026-12-26', 'd + N = r', '95', '96', '189', '1 \u2264 s', 'k \u2264 s',
                   '3 \u2264 s', 'def %d' % STMT_PINS['def'], 'inductive %d' % STMT_PINS['inductive']]
    cites = ['10.5281/zenodo.24578155', '10.5281/zenodo.24774918', 'arXiv:2612.34217', 'arXiv:1206.5501', 'arXiv:2611.23622', 'arXiv:2603.07280']
    for name, text, want in (('README.md', readme, each + cites), ('PROOFS.md', proofs, each)):
        missing = [w for w in want if not has(text, w)]
        need(not missing, '%s lacks: %s' % (name, ', '.join(missing)))
        names = [n for n in PUBLIC if '`%s`' % n not in text]
        need(not names, '%s does not name: %s' % (name, ', '.join(names)))
        group = re.search(r'`[A-Za-z0-9_]*_\*`', text)
        need(group is None, '%s: group notation %s instead of theorem names' % (name, group.group() if group else ''))
    code = strip(text_of(files[PUBLIC_MODULE.replace('.', '/') + '.lean']))
    lean_order = [n for n in re.findall(r'^theorem\s+(\S+)', code, re.M) if n in PUBLIC]
    stmt_order = re.findall(r'^theorem %s\.(\S+) :' % PKG, text_of(files['STATEMENTS.txt']), re.M)
    for where, order in (('PublicTheorem.lean', lean_order), ('README.md table', table_names(readme, '## Main results')),
                         ('PROOFS.md index', table_names(proofs, '## Index')), ('STATEMENTS.txt', stmt_order)):
        k = next((i for i in range(min(len(order), len(PUBLIC))) if order[i] != PUBLIC[i]), min(len(order), len(PUBLIC)))
        need(order == PUBLIC, 'theorem order in %s differs from PUBLIC at position %d (%s)'
             % (where, k + 1, order[k] if k < len(order) else '<end>'))
    return ('README.md and PROOFS.md each: %d measured numbers, citations and all %d public theorems; the same order '
            'in PublicTheorem.lean, README.md, PROOFS.md, STATEMENTS.txt' % (len(pins), len(PUBLIC)))


# ---------------------------------------------------------------- toolchain

class Tools:
    lake = None
    bin = None
    export = None
    checker = None
    nanoda = None


T = Tools()


def find_lake():
    elan = os.path.join(os.path.expanduser('~'), '.elan', 'bin')
    for cand in (shutil.which('lake', path=elan), shutil.which('lake')):
        if cand:
            return cand
    raise Fail('lake not found (install elan: https://github.com/leanprover/elan)')


def find_tool(env, names):
    if os.environ.get(env):
        path = os.environ[env]
        need(os.path.isfile(path), '%s=%s is not a file' % (env, path))
        return path
    for name in names:
        for cand in (shutil.which(name, path=T.bin), shutil.which(name)):
            if cand:
                return cand
    return None


def check_toolchain():
    T.lake = find_lake()
    code, out, err = run([T.lake, 'env', 'lean', '--version'], limit=1800)
    need(code == 0 and ('version %s' % LEAN_VERSION) in out, 'Lean %s not active: %s' % (LEAN_VERSION, short(err or out)))
    code, out, err = run([T.lake, 'env', 'lean', '--print-prefix'], limit=600)
    need(code == 0 and out.strip(), 'lean --print-prefix failed: ' + short(err))
    T.bin = os.path.join(out.strip(), 'bin')
    T.export = find_tool('LEANEXPORT', ['leanexport', 'lean4export'])
    T.checker = find_tool('LEANCHECKER', ['leanchecker'])
    T.nanoda = find_tool('NANODA', ['nanoda_bin', 'nanoda'])
    found = ['leanexport' if T.export else 'leanexport MISSING', 'leanchecker' if T.checker else 'leanchecker MISSING',
             'nanoda' if T.nanoda else 'nanoda MISSING']
    return 'Lean %s via %s; %s' % (LEAN_VERSION, os.path.basename(T.lake), ', '.join(found))


def check_diagnostics(text, module):
    """Lean diagnostics are `warning:`/`error:` at the start of a line or after `file:line:col:`."""
    m = DIAGNOSTIC.search(text)
    if m is not None:
        a, b = text.rfind('\n', 0, m.start()) + 1, text.find('\n', m.end())
        raise Fail('lake build %s printed a diagnostic: %s' % (module, short(text[a:b if b >= 0 else len(text)])))
    return 'no diagnostics'


def build(base, modules=None):
    files = tree(base)
    mods = lean_modules(files)
    order = topo(mods)
    if modules is not None:
        order = [m for m in order if m in modules]
    built = 0
    for m in order:
        code, out, err = run([T.lake, 'build', '+%s:olean' % m], cwd=base, limit=7200)
        text = out + '\n' + err
        need(code == 0, 'lake build %s failed: %s' % (m, short(text[-1500:], 1500)))
        check_diagnostics(text, m)
        built += len(re.findall(r'Built %s\b' % re.escape(m), text))
    return order, built


def check_build():
    order, built = build(ROOT)
    return '%d modules, one `lake build +Module:olean` at a time in import order (%d rebuilt now)' % (len(order), built)


def check_print_axioms(base, tmp, names, root=PKG):
    q = os.path.join(tmp, 'Axioms.lean')
    with open(q, 'w', encoding='utf-8', newline='\n') as f:
        f.write('import %s\n' % root + ''.join('#print axioms %s\n' % n for n in names))
    code, out, err = run([T.lake, 'env', 'lean', q], cwd=base, limit=1800)
    need(code == 0, '#print axioms failed: ' + short(err or out))
    clean = re.findall(r"'([^']+)' does not depend on any axioms", out)
    dirty = [ln for ln in out.splitlines() if 'depends on axioms' in ln]
    need(sorted(clean) == sorted(names), '#print axioms: %d theorem(s) depend on axioms: %s'
         % (len(names) - len(clean), short(' '.join(dirty), 200)))
    return '%d public theorems: does not depend on any axioms' % len(names)


def scan(base, tmp, roots=(PKG,)):
    names, tops = os.path.join(tmp, 'names.txt'), os.path.join(tmp, 'tops.txt')
    code, out, err = run([T.lake, 'env', 'lean', '--run', os.path.join('tools', 'AxiomScan.lean'), names, tops]
                         + list(roots), cwd=base, limit=3600)
    m = re.search(r'^SCAN (.*)$', out, re.M)
    need(m is not None, 'axiom scan did not finish: ' + short(err or out))
    got = dict((k, int(v)) for k, v in re.findall(r'(\w+)=(\d+)', m.group(1)))
    bad = re.findall(r'^BAD .*$', out, re.M)
    need(code == 0 and got.get('bad') == 0 and got.get('axioms') == 0,
         'axiom scan: %s; %s' % (m.group(1), '; '.join(bad[:4])))
    return got, names, tops


def check_scan(tmp):
    got, names, tops = scan(ROOT, tmp)
    need(got == SCAN_PINS, 'axiom scan counts differ from the pinned values: %s' % got)
    return ('%d modules, %s declarations (%s theorems) traced directly, %d compiler auxiliaries left out, '
            '%s constants reached, 0 axioms' % (got['modules'], '{:,}'.format(got['decls']),
                                                 '{:,}'.format(got['theorems']), got['aux'], '{:,}'.format(got['reach'])))


def statements(base):
    code, out, err = run([T.lake, 'env', 'lean', '--run', os.path.join('tools', 'Statements.lean'), PUBLIC_MODULE]
                         + PUBLIC_NAMES, cwd=base, limit=1800)
    need(code in (0, 1) and 'STATEMENTS ' in out, 'statement tool failed: ' + short(err or out))
    return out.replace('\r\n', '\n')


def check_statements(base=ROOT, lock=None):
    out = statements(base)
    if lock is None:
        with open(os.path.join(ROOT, 'STATEMENTS.txt'), 'rb') as f:
            lock = text_of(f.read())
    if out != lock:
        a, b = out.splitlines(), lock.splitlines()
        i = next((k for k in range(min(len(a), len(b))) if a[k] != b[k]), min(len(a), len(b)))
        where = [ln for ln in a[:i + 1] if ln.startswith(('theorem ', 'def ', 'inductive '))]
        raise Fail('statements differ from STATEMENTS.txt at line %d (%s): %s'
                   % (i + 1, where[-1].split(' :')[0] if where else '?', short(a[i] if i < len(a) else '<end>', 160)))
    m = re.search(r'^STATEMENTS (.*)$', out, re.M)
    got = dict((k, int(v)) for k, v in re.findall(r'(\w+)=(\d+)', m.group(1)))
    need(got == STMT_PINS, 'statement counts differ: %s' % got)
    return ('%d public theorems equal STATEMENTS.txt; their statements use %d definitions (def %d, inductive %d), '
            'all in %s' % (got['theorems'], got['definitions'], got['def'], got['inductive'], PUBLIC_MODULE))


# ---------------------------------------------------------------- export, leanchecker, nanoda

def bare(name):
    return name.replace('\u00ab', '').replace('\u00bb', '')


def entries(path):
    table = {0: ''}
    with open(path, encoding='utf-8') as f:
        for line in f:
            if not line.strip():
                continue
            rec = json.loads(line)
            if 'in' in rec:
                part = rec.get('str') or rec['num']
                table[rec['in']] = (table[part['pre']] + '.' + str(part.get('str', part.get('i')))).lstrip('.')
                continue
            for kind in ('axiom', 'quot', 'def', 'thm', 'opaque', 'inductive'):
                if kind in rec:
                    e = rec[kind]
                    group = e['types'] + e['ctors'] + e['recs'] if kind == 'inductive' else [e]
                    yield kind, [table[x['name']] for x in group]


def export(base, root, names, path):
    code, _, err = run([T.lake, 'env', T.export, root, '--'] + names, cwd=base, out=path, limit=3600)
    need(code == 0 and not err.strip(), 'leanexport failed: ' + short(err))


def count_export(path, names):
    kinds, have, axioms, opaques = {}, set(), [], []
    for kind, group in entries(path):
        kinds[kind] = kinds.get(kind, 0) + 1
        have.update(group)
        if kind == 'axiom':
            axioms += group
        if kind == 'opaque':
            opaques += group
    need(not axioms, 'export contains %d axiom entries: %s' % (len(axioms), ', '.join(axioms[:4])))
    need(set(opaques) <= CORE_OPAQUE, 'export contains opaque constants outside the core list: %s'
         % sorted(set(opaques) - CORE_OPAQUE))
    missing = [n for n in names if bare(n) not in have]
    need(not missing, 'export lacks %d package declarations: %s' % (len(missing), ', '.join(missing[:3])))
    return kinds


def check_export(tmp, names_file, tops_file, path):
    with open(names_file, encoding='utf-8') as f:
        names = f.read().splitlines()
    with open(tops_file, encoding='utf-8') as f:
        tops = [t for t in f.read().splitlines() if t]
    names = [n for n in names if n]
    export(ROOT, PKG, tops, path)
    kinds = count_export(path, names)
    return ('%d top names exported; all %s package declarations present, no axiom entries, %s, %s bytes'
            % (len(tops), '{:,}'.format(len(names)), json.dumps(kinds, sort_keys=True), '{:,}'.format(os.path.getsize(path))))


def check_leanchecker(path):
    code, out, err = run([T.checker, '--from-export', path], limit=14400)
    need(code == 0 and 'accepts the solution' in out + err, 'leanchecker rejected the export: ' + short(err or out))
    return 'Lean default kernel accepts the solution'


def check_nanoda(path, want=NANODA_DECLS):
    config = path + '.nanoda.json'
    with open(config, 'w', encoding='utf-8') as f:
        json.dump({'export_file_path': path, 'use_stdin': False, 'num_threads': 2, 'permitted_axioms': [],
                   'unpermitted_axiom_hard_error': True, 'nat_extension': True, 'string_extension': True,
                   'print_success_message': True, 'pp_to_stdout': True}, f)
    code, out, err = run([T.nanoda, config], limit=14400)
    m = re.search(r'Checked (\d+) declarations with no (?:typechecker )?errors', out + err)
    need(code == 0 and m is not None, 'nanoda rejected the export: ' + short(err or out))
    need(want is None or int(m.group(1)) == want, 'nanoda checked %s declarations, expected %s' % (m.group(1), want))
    return 'permitted_axioms [] : %s declarations checked with no errors' % '{:,}'.format(int(m.group(1)))


# ---------------------------------------------------------------- normal run

class Board:
    def __init__(self):
        self.bad, self.warn, self.start = 0, 0, seconds()

    def step(self, title, check, *args):
        t0 = seconds()
        try:
            words, ok = check(*args), True
        except Fail as e:
            words, ok = str(e), False
        self.bad += not ok
        say('[%s] %-11s %s (%d s)' % ('PASS' if ok else 'FAIL', title, words, seconds() - t0))
        return ok

    def warning(self, title, words):
        self.warn += 1
        say('[WARN] %-11s %s' % (title, words))

    def skip(self, titles):
        self.bad += len(titles)
        say('[FAIL] %s not run because an earlier step failed' % ', '.join(titles))


def normal(tmp):
    board = Board()
    files = tree()
    board.step('files', check_files, files)
    board.step('hashes', check_hashes, files)
    board.step('clean', check_clean, files)
    board.step('static', check_static, files)
    board.step('python', check_python, files)
    board.step('checker', check_checker)
    board.step('docs', check_docs, files)
    if not board.step('toolchain', check_toolchain):
        board.skip(['build', 'axioms', 'scan', 'statements', 'export', 'leanchecker', 'nanoda'])
    elif not board.step('build', check_build):
        board.skip(['axioms', 'scan', 'statements', 'export', 'leanchecker', 'nanoda'])
    else:
        board.step('axioms', check_print_axioms, ROOT, tmp, PUBLIC_NAMES)
        holder = {}

        def scan_step():
            got, names, tops = scan(ROOT, tmp)
            holder['names'], holder['tops'] = names, tops
            need(got == SCAN_PINS, 'axiom scan counts differ from the pinned values: %s' % got)
            return ('%d modules, %s declarations (%s theorems) traced directly, %d compiler auxiliaries left out, '
                    '%s constants reached, 0 axioms' % (got['modules'], '{:,}'.format(got['decls']),
                                                         '{:,}'.format(got['theorems']), got['aux'],
                                                         '{:,}'.format(got['reach'])))
        scanned = board.step('scan', scan_step)
        board.step('statements', check_statements)
        exported = os.path.join(tmp, 'export.ndjson')
        if not T.export:
            board.warning('export', 'leanexport NOT FOUND: leanchecker and nanoda cannot be run (set LEANEXPORT)')
        elif not scanned:
            board.skip(['export', 'leanchecker', 'nanoda'])
        elif board.step('export', check_export, tmp, holder['names'], holder['tops'], exported):
            if T.checker:
                board.step('leanchecker', check_leanchecker, exported)
            else:
                board.warning('leanchecker', 'leanchecker NOT FOUND: kernel replay SKIPPED (set LEANCHECKER)')
            if T.nanoda:
                board.step('nanoda', check_nanoda, exported)
            else:
                board.warning('nanoda', 'nanoda_bin NOT FOUND: independent kernel check SKIPPED (set NANODA)')
    code = 0 if board.bad == 0 else 1
    say('total %d s, WARNINGS=%d' % (seconds() - board.start, board.warn))
    say('BAD=%d' % board.bad)
    say('EXIT=%d' % code)
    return code


# ---------------------------------------------------------------- force-fail

def replace_once(text, old, new):
    need(text.count(old) == 1, 'plant site not found exactly once: %r' % old[:60])
    out = text.replace(old, new)
    need(out != text, 'plant changed nothing')
    return out


WEAK_OLD = ('theorem j42_f2_lower : \u2200 r, BilinRankLE (mulJ F2 4) r \u2192 13 \u2264 r := fun r h =>\n'
            '  Js2.j42_f2_lower r')
WEAK_NEW = ('theorem j42_f2_lower : \u2200 r, BilinRankLE (mulJ F2 4) r \u2192 12 \u2264 r := fun r h =>\n'
            '  Nat.le_of_succ_le <| Js2.j42_f2_lower r')
PLANTED = '''import LocalAlgebraRank.PublicTheorem

namespace LocalAlgebraRank.Planted

axiom plantedAxiom : False

theorem plantedUse : (1 : Nat) = 2 := plantedAxiom.elim

theorem plantedLit : 9173 + 1 = 9174 := rfl

end LocalAlgebraRank.Planted
'''
PLANTED_SORRY = '''import LocalAlgebraRank.PublicTheorem

theorem LocalAlgebraRank.plantedSorry : (1 : Nat) = 2 := sorry
'''
PLANTED_IMPLICIT = '''import LocalAlgebraRank.PublicTheorem

theorem LocalAlgebraRank.plantedImplicit (x : \u03b1) : x = x := rfl
'''
CHECKER_PLANTS = [('table', 'A'), ('certs', 'E'), ('witness', 'F'), ('json', 'F')]


def attempt(why, check, *args):
    try:
        return False, 'passed anyway: %s' % check(*args)
    except Fail as e:
        return why in str(e), str(e)


def tamper_nat(src, dst):
    with open(src, encoding='utf-8') as f:
        text = f.read()
    need(text.count('"natVal":"9173"') == 1, 'export does not contain the literal 9173 exactly once')
    with open(dst, 'w', encoding='utf-8', newline='\n') as f:
        f.write(text.replace('"natVal":"9173"', '"natVal":"9172"'))


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write(text)


def checker_plant(name, row):
    code, out, _ = checker(name)
    hit = re.search(r'^%s .*?BAD [1-9]' % row, out, re.M)
    need(not (code != 0 and hit), 'integer checker rejects: row %s' % row)
    return 'exit %d, %s' % (code, short(out[-200:], 160))


def force_fail(tmp):
    tally = {'caught': 0, 'missed': 0}
    files = tree()
    say('controls: the honest package must pass the checks that the plants attack')
    board = Board()
    board.step('files', check_files, files)
    board.step('hashes', check_hashes, files)
    board.step('clean', check_clean, files)
    board.step('static', check_static, files)
    board.step('python', check_python, files)
    board.step('docs', check_docs, files)
    board.step('diagnostics', check_diagnostics, 'Built LocalAlgebraRank.error_test\nBuilt pkg/error-test/warning.lean (1s)\n'
               'Build completed successfully.\n', 'control')
    lean_ok = board.step('toolchain', check_toolchain) and board.step('build', check_build)
    if lean_ok:
        board.step('statements', check_statements)
        board.step('scan', check_scan, tmp)
    if board.bad:
        say('the honest package fails a control; plants cannot be told apart')
        say('EXIT=2')
        return 2

    def plant(title, why, check, *args):
        ok, words = attempt(why, check, *args)
        tally['caught' if ok else 'missed'] += 1
        say('[%s] %s -- %s' % ('CAUGHT' if ok else 'MISSED', title, short(words, 170)))

    readme, proofs, pubsrc = files['README.md'], files['PROOFS.md'], files['LocalAlgebraRank/PublicTheorem.lean']
    for title, why, change in [
            ('clean: letter outside the allowed blocks (U+0416) in README.md', 'allowed blocks U+0416',
             {'README.md': readme + '\n\u0416\n'.encode('utf-8')}),
            ('clean: zero-width space in PublicTheorem.lean', 'allowed blocks U+200B',
             {'LocalAlgebraRank/PublicTheorem.lean': pubsrc.replace(b'theorem ', '\u200btheorem '.encode('utf-8'), 1)}),
            ('clean: right-to-left override in PROOFS.md', 'allowed blocks U+202E',
             {'PROOFS.md': proofs + '\u202e\n'.encode('utf-8')}),
            ('clean: byte order mark in PROOFS.md', 'byte order mark', {'PROOFS.md': b'\xef\xbb\xbf' + proofs}),
            ('clean: NUL byte in README.md', 'control character U+0000', {'README.md': readme + b'\x00\n'}),
            ('clean: one CRLF line in README.md', 'mixed line endings', {'README.md': readme.replace(b'\n', b'\r\n', 1)}),
            ('clean: byte that is not UTF-8', 'not UTF-8', {'README.md': readme + b'\xff\n'}),
            ('clean: non-ASCII letter in .gitattributes', 'ASCII-only file',
             {'.gitattributes': files['.gitattributes'] + '# \u00e9\n'.encode('utf-8')}),
            ('clean: file name with a space', 'file name outside', {'check/extra notes.txt': b'x\n'})]:
        plant(title, why, check_clean, dict(files, **change))
    plant('files: CITATION.cff license changed', 'CITATION.cff lacks: license: MIT', check_files,
          dict(files, **{'CITATION.cff': files['CITATION.cff'].replace(b'license: MIT', b'license: Apache-2.0')}))
    target = 'LocalAlgebraRank/Jsk/Mono.lean'
    flipped = files[target][:-1] + bytes([files[target][-1] ^ 0x01])
    plant('hashes: one byte of %s' % target, target + ': SHA-256 differs', check_hashes, dict(files, **{target: flipped}))
    mono = files[target].decode('utf-8')
    for title, why, text in [
            ('static: proof ended by sorry', 'forbidden word sorry', mono + '\ntheorem planted : False := sorry\n'),
            ('static: axiom declaration', 'forbidden word axiom', mono + '\naxiom planted : False\n'),
            ('static: native_decide', 'forbidden word native_decide',
             mono + '\ntheorem planted : 1 = 1 := by native_decide\n'),
            ('static: kernel-check switch', 'forbidden word debug', mono + '\nset_option debug.skipKernelTC true\n'),
            ('static: option outside the list', 'option not allowed', mono + '\nset_option maxRecDepth 100000\n'),
            ('static: import of Mathlib', 'import outside the package', 'import Mathlib\n' + mono)]:
        plant(title, why, check_static, dict(files, **{target: text.encode('utf-8')}))
    chk = files['check/integer_check.py']
    plant('python: floating-point division in the checker', 'floating-point operations', check_python,
          dict(files, **{'check/integer_check.py': chk + b'\nHALF = 1 / 2\n'}))
    rows = readme.split(b'\n')
    i = rows.index(b'| `two_ne_zero_F5` | `2 \xe2\x89\xa0 0` in `F_5` |')
    for title, why, change in [
            ('docs: README.md alone, 5,590 -> 5,591', 'README.md lacks: 5,590',
             {'README.md': readme.replace(b'5,590', b'5,591')}),
            ('docs: PROOFS.md alone, 11,024 -> 11,025', 'PROOFS.md lacks: 11,024',
             {'PROOFS.md': proofs.replace(b'11,024', b'11,025')}),
            ('docs: PROOFS.md alone, 37 public -> 36 public', 'PROOFS.md lacks: 37 public',
             {'PROOFS.md': proofs.replace(b'37 public', b'36 public')}),
            ('docs: two rows of the README.md table swapped', 'order in README.md table differs',
             {'README.md': b'\n'.join(rows[:i] + [rows[i + 2], rows[i + 1], rows[i]] + rows[i + 3:])}),
            ('docs: group notation in PROOFS.md', 'group notation',
             {'PROOFS.md': proofs.replace(b'`j42_upper13`, `j42_no12`', b'`j42_*`', 1)})]:
        plant(title, why, check_docs, dict(files, **change))
    plant('build: Lean warning line in lake output', 'printed a diagnostic', check_diagnostics,
          'Built LocalAlgebraRank.Jsk.Mono\nwarning: ././LocalAlgebraRank/Jsk/Mono.lean:3:0: unused variable\n', 'test')
    for name, row in CHECKER_PLANTS:
        plant('checker: planted fault %s' % name, 'integer checker rejects: row %s' % row, checker_plant, name, row)
    # Lean plants in a copy of the package (with its build folder)
    copy = os.path.join(tmp, 'pkg')
    shutil.copytree(ROOT, copy, ignore=shutil.ignore_patterns('__pycache__'))
    pub = os.path.join(copy, 'LocalAlgebraRank', 'PublicTheorem.lean')
    with open(pub, encoding='utf-8') as f:
        weak = replace_once(f.read(), WEAK_OLD, WEAK_NEW)
    write(pub, weak)
    write(os.path.join(copy, 'LocalAlgebraRank', 'Planted.lean'), PLANTED)

    def weak_lock():
        build(copy, [PUBLIC_MODULE, PKG])
        return check_statements(copy)
    plant('statements: j42_f2_lower weakened to 12 <= r (compiles)', 'j42_f2_lower', weak_lock)

    def built_planted():
        build(copy, ['LocalAlgebraRank.Planted'])
    try:
        built_planted()
        planted_ok = True
    except Fail as e:
        planted_ok = False
        say('[MISSED] planted module did not compile, axiom plants have no target: %s' % short(e))
        tally['missed'] += 1
    if planted_ok:
        sub = os.path.join(tmp, 'planted')
        os.makedirs(sub)
        plant('#print axioms: theorem using a declared axiom', 'depends on axioms', check_print_axioms, copy, sub,
              [PKG + '.Planted.plantedUse'], PKG + '.Planted')
        plant('scan: theorem using a declared axiom', 'BAD axiom', lambda: scan(copy, sub, (PKG, PKG + '.Planted'))[0])
        if T.export:
            ax = os.path.join(tmp, 'axiom.ndjson')
            lit = os.path.join(tmp, 'lit.ndjson')
            export(copy, PKG + '.Planted', [PKG + '.Planted.plantedUse'], ax)
            export(copy, PKG + '.Planted', [PKG + '.Planted.plantedLit'], lit)
            plant('export: axiom entry', 'axiom entries', count_export, ax, [PKG + '.Planted.plantedUse'])
            if T.nanoda:
                plant('nanoda: export with an axiom', 'nanoda rejected', check_nanoda, ax, None)
            ctl = []
            if T.checker:
                ctl.append(check_leanchecker(lit))
            if T.nanoda:
                ctl.append(check_nanoda(lit, None))
            say('control: untampered literal export accepted (%s)' % '; '.join(ctl))
            bad_lit = os.path.join(tmp, 'lit_bad.ndjson')
            tamper_nat(lit, bad_lit)
            if T.checker:
                plant('leanchecker: literal 9173 -> 9172 in the export', 'leanchecker rejected', check_leanchecker, bad_lit)
            if T.nanoda:
                plant('nanoda: literal 9173 -> 9172 in the export', 'nanoda rejected', check_nanoda, bad_lit, None)
        else:
            say('[WARN] leanexport not found: export plants skipped')
    write(os.path.join(copy, 'LocalAlgebraRank', 'PlantedSorry.lean'), PLANTED_SORRY)
    plant('build: theorem proved by sorry (warningAsError)', 'declaration uses `sorry`', build, copy,
          ['LocalAlgebraRank.PlantedSorry'])
    write(os.path.join(copy, 'LocalAlgebraRank', 'PlantedImplicit.lean'), PLANTED_IMPLICIT)
    plant('build: auto-bound implicit (autoImplicit=false)', 'autoImplicit` option is set to `false', build, copy,
          ['LocalAlgebraRank.PlantedImplicit'])
    total = tally['caught'] + tally['missed']
    code = 1 if tally['missed'] == 0 else 3
    say('PLANTS=%d CAUGHT=%d MISSED=%d' % (total, tally['caught'], tally['missed']))
    say('EXIT=%d' % code)
    return code


def main(argv):
    if argv not in ([], ['--force-fail']):
        say(__doc__)
        return 2
    tmp = tempfile.mkdtemp(prefix='lar_verify_')
    try:
        return (force_fail if argv else normal)(tmp)
    except Exception as e:
        if not isinstance(e, Fail):
            say(traceback.format_exc())
        say('stopped: %s' % e)
        say('EXIT=2')
        return 2
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
