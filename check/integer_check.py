#!/usr/bin/env python3
"""integer_check.py -- independent exact-integer checks for the LocalAlgebraRank package.

Standard library only, integer arithmetic only (FloatOps=0).

  python check/integer_check.py               run every check; success prints BAD=0, FloatOps=0, EXIT=0
  python check/integer_check.py --force-fail  plant each fault in turn; EXIT=1 if every fault is caught,
                                              EXIT=3 if one is missed
  python check/integer_check.py --plant NAME  plant one fault only (used by verify.py)

The rows are written from the mathematical definitions, not from the Lean proofs.  Row F and the
last part of row G read the certificate lists and witness lists out of the Lean sources, to check
that the counts stated in README.md / PROOFS.md and the witnesses used by the Lean proofs are the
ones checked here.

  A  multiplication table of J_{s,k} = K[X,e]/(X^s, e^2, X^k e) (rule `jprodK`): equal to the
     monomial model; commutative, unital and associative for 1 <= s <= 9, 0 <= k <= s; for k = 2
     equal to the rule `jprod` of J_{s,2}; NOT associative for k = s + 1, 2 <= s <= 8
     (so `mulJK_assoc` needs k <= s).
  B  quotient maps J_{s+1,k} -> J_{s,k} (kill X^s; needs k <= s, 1 <= s) and J_{s,k+1} -> J_{s,k}
     (kill e X^k; needs k + 1 <= s): products, unit, surjective, kernel a square-zero ideal.
     Cells violating the hypotheses (s = k = 0, k = s + 1) must fail.
  C  Theorem M chains: every step of the path (s,k) -> (s,k0) -> (s0,k0) is a map of row B.
  D  reductions: over F_2 every 2 <= k <= s with s + k >= 6 dominates (4,2) or (3,3) with excess
     >= 1; over every field every 2 <= k <= s with 3 <= s dominates (3,2); (2,2) does not.
  E  F_2 no-placement search (no certificate): for J_{4,2} and J_{3,3} (both n = 6) no pair of the
     189 pairs (a, b) with 1 in span{a, b} admits a placement; control: J_{3,2} has an open pair.
  F  Lean certificate lists (read from the sources): 96 entries each = 95 classes under the swap
     (a,b) <-> (b,a) plus one duplicate class {(0,1), (1,0)}; together they cover all 189 pairs.
  G  witness tensors: F_2 J_{4,2} 13 terms, F_4 J_{3,3} 12, F_5 J_{2,2} 7, F_2 J_{1,0} 1 (all
     n^3 cells); F_5 J_{4,3} 14 and F_7 J_{4,4} 16 (JSON files in this folder); the Lean lists
     w13u/w13v/w13w, w12u/w12v/w12w, w7u/w7v/w7w are the lists checked here.
  H  the 2(s+2)-term construction for J_{s,2} (interpolation at 2s - 6 points) over
     F_2, F_3, F_4, F_5, F_7, F_8, F_9, F_16 and Q: exact n^3 tensor whenever |K| >= 2s - 5.
  I  characteristic 2: the elements w43 / w44 square to 0 over F_2 and F_4 (all elements);
     control: over F_3 some w43 has nonzero square.
  J  field laws of every finite field used (exhaustive) and of Q (sample).
"""
import ast
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LEAN = os.path.join(ROOT, 'LocalAlgebraRank')

PLANT = None   # name of the planted fault (None = honest run)

# F_2 J_{4,2} 13-term witness: per term (u, v, w) as 6-bit masks over the basis 1, X, X^2, X^3, e, eX
W13 = [[7, 3, 36], [18, 19, 38], [16, 17, 54], [8, 5, 45], [4, 2, 44], [36, 1, 32], [9, 5, 37], [1, 12, 8],
       [1, 38, 32], [19, 18, 6], [11, 4, 9], [17, 16, 22], [10, 4, 1]]
# F_4 J_{3,3} 12-term and F_5 J_{2,2} 7-term witnesses: vectors written as sum_i c_i q^i
W12 = ([1, 368, 1108, 356, 508, 136, 428, 205, 1, 137, 625, 805],
       [1, 672, 1, 133, 821, 926, 201, 416, 1956, 364, 200, 744],
       [1, 528, 1024, 1876, 1552, 2036, 68, 196, 1024, 2788, 3428, 3600])
W7 = ([1, 375, 466, 436, 281, 66, 65],
      [1, 375, 466, 436, 281, 66, 65],
      [456, 435, 155, 215, 120, 105, 420])


# ---------------------------------------------------------------- A. tables

def jprodK(s, k, i, j):
    """Index t < s is X^t, index s + t (t < k) is e X^t.  Returns the index of e_i e_j or None (= 0)."""
    if s <= i:
        if s <= j:
            return None
        t = (i - s) + j
        return s + t if t < k else None
    if s <= j:
        t = i + (j - s)
        return s + t if t < k else None
    r = i + j
    if PLANT == 'table' and (s, k, i, j) == (4, 3, 1, 2):
        r = 2
    return r if r < s else None


def jprod2(s, i, j):
    """The separate rule `jprod` of J_{s,2}."""
    if s <= i:
        if s <= j:
            return None
        return s + ((i - s) + j) if (i - s) + j < 2 else None
    if s <= j:
        return s + (i + (j - s)) if i + (j - s) < 2 else None
    return i + j if i + j < s else None


def model(s, k, i, j):
    """Monomial model: (e-exponent, X-exponent) multiply; e^2 = 0, X^s = 0, X^k e = 0."""
    a = (1, i - s) if i >= s else (0, i)
    b = (1, j - s) if j >= s else (0, j)
    e, d = a[0] + b[0], a[1] + b[1]
    if e >= 2:
        return None
    if e == 1:
        return s + d if d < k else None
    return d if d < s else None


def table(s, k):
    n = s + k
    return [[jprodK(s, k, i, j) for j in range(n)] for i in range(n)]


def assoc_bad(P):
    n = len(P)
    bad = 0
    for i in range(n):
        for j in range(n):
            for t in range(n):
                a = None if P[i][j] is None else P[P[i][j]][t]
                b = None if P[j][t] is None else P[i][P[j][t]]
                bad += a != b
    return bad


def check_table(s, k):
    n = s + k
    P = table(s, k)
    bad = 0
    for i in range(n):
        if P[0][i] != i or P[i][0] != i:
            bad += 1
        for j in range(n):
            bad += P[i][j] != model(s, k, i, j)
            bad += P[i][j] != P[j][i]
    bad += assoc_bad(P)
    if k == 2:
        bad += sum(P[i][j] != jprod2(s, i, j) for i in range(n) for j in range(n))
    return bad


def check_nonassoc():
    """k = s + 1, s >= 2: X^(s-1) (X e) = e X^s != 0 but (X^(s-1) X) e = 0.
    (For s = 1 the extra basis element e X is never produced, and the table is associative.)"""
    bad = 0
    for s in range(2, 9):
        bad += assoc_bad(table(s, s + 1)) == 0
    bad += assoc_bad(table(1, 2)) != 0
    return bad, 8


# ---------------------------------------------------------------- B. quotient maps

def quot_ok(big, small, c, phi):
    PB, PS = table(*big), table(*small)
    nb, ns = len(PB), len(PS)
    if not (0 <= c < nb) or phi(c) is not None:
        return False
    if sorted(phi(i) for i in range(nb) if i != c) != list(range(ns)):
        return False

    def img(x):
        return None if x is None else phi(x)
    for i in range(nb):
        for j in range(nb):
            if i != c and j != c and img(PB[i][j]) != PS[phi(i)][phi(j)]:
                return False
    if phi(0) != 0 or any(PS[0][i] != i for i in range(ns)) or any(PB[0][i] != i for i in range(nb)):
        return False
    for j in range(nb):
        if PB[c][j] not in (None, c) or PB[j][c] not in (None, c):
            return False
    return PB[c][c] is None


def phi_s(s, k):
    """J_{s+1,k} -> J_{s,k}: X^t -> X^t (t < s), X^s -> 0, e X^t (index s+1+t) -> e X^t (index s+t)."""
    def f(i):
        if i < s:
            return i
        if i == s:
            return None
        if PLANT == 'quot' and (s, k) == (4, 3):
            return i
        return i - 1
    return f


def phi_k(s, k):
    """J_{s,k+1} -> J_{s,k}: e X^k (index s+k) -> 0, the rest unchanged."""
    return lambda i: None if i == s + k else i


def step_s_ok(s, k):
    return quot_ok((s + 1, k), (s, k), s, phi_s(s, k))


def step_k_ok(s, k):
    return quot_ok((s, k + 1), (s, k), s + k, phi_k(s, k))


SMAX = 9


def check_quot():
    ok_s, ok_k, bad, cnt = set(), set(), 0, 0
    for s in range(1, SMAX + 1):
        for k in range(0, s + 1):
            cnt += 1
            if step_s_ok(s, k):
                ok_s.add((s, k))
            else:
                bad += 1
    for s in range(1, SMAX + 1):
        for k in range(0, s):
            cnt += 1
            if step_k_ok(s, k):
                ok_k.add((s, k))
            else:
                bad += 1
    neg = [(0, 0)] + [(s, s + 1) for s in range(1, 6)]
    neg_bad = sum(step_s_ok(s, k) for s, k in neg)
    return ok_s, ok_k, bad + neg_bad, cnt, len(neg)


# ---------------------------------------------------------------- C. Theorem M chains

def path(s, k, s0, k0):
    steps = []
    if PLANT == 'chain':
        steps += [('s', t, k) for t in range(s - 1, s0 - 1, -1)]
        steps += [('k', s0, t) for t in range(k - 1, k0 - 1, -1)]
        return steps
    steps += [('k', s, t) for t in range(k - 1, k0 - 1, -1)]
    steps += [('s', t, k0) for t in range(s - 1, s0 - 1, -1)]
    return steps


def check_chain(ok_s, ok_k):
    bad = tuples = 0
    for s in range(1, SMAX + 1):
        for k in range(1, s + 1):
            for s0 in range(1, s + 1):
                for k0 in range(1, min(k, s0) + 1):
                    tuples += 1
                    st = path(s, k, s0, k0)
                    good = all((a, b) in (ok_s if d == 's' else ok_k) for d, a, b in st)
                    bad += (not good) or len(st) != (s - s0) + (k - k0)
    return bad, tuples


# ---------------------------------------------------------------- D. reductions

def dom(cell, base):
    (s, k), (s0, k0) = cell, base
    return s0 <= s and k0 <= k and k0 <= s0 and 1 <= k0


def check_reduce():
    bad = f2 = low = 0
    floor13 = 13 if PLANT != 'reduce' else 12
    for s in range(2, 70):
        for k in range(2, s + 1):
            if s + k >= 6:
                f2 += 1
                base = (4, 2) if k == 2 else (3, 3)
                steps = (s - base[0]) + (k - base[1])
                bad += not (dom((s, k), base) and floor13 + 2 * steps >= 2 * (s + k) + 1)
    for s in range(1, 70):
        for k in range(1, s + 1):
            low += 1
            bad += not (dom((s, k), (1, 1)) and 3 + 2 * ((s - 1) + (k - 1)) == 2 * (s + k) - 1)
            if k >= 2 and s >= 3:
                bad += not (dom((s, k), (3, 2)) and 10 + 2 * ((s - 3) + (k - 2)) == 2 * (s + k))
    bad += dom((2, 2), (3, 2))
    return bad, f2, low


# ---------------------------------------------------------------- E. F_2 placement search

def bmul(s, k, x, y):
    r = 0
    n = s + k
    for i in range(n):
        if x >> i & 1:
            for j in range(n):
                if y >> j & 1:
                    t = jprodK(s, k, i, j)
                    if t is not None:
                        r ^= 1 << t
    return r


def par(f, v):
    return bin(f & v).count('1') & 1


def sp2(w, x, y):
    return w == 0 or w == x or w == y or w == (x ^ y)


def bits(m):
    while m:
        low = m & -m
        yield low.bit_length() - 1
        m ^= low


def spans(vs, n):
    basis = []
    for v in vs:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
            if len(basis) == n:
                return True
    return False


def no_placement(MUL, n, a, b):
    """True if the pair (a, b) admits no placement (left n functionals a basis, right n functionals a
    basis, all compatible, with the unit in position): arc consistency + functional branching, depth 2."""
    N = 1 << n

    def comp(l, r):
        return sp2(MUL[l[0]][r[0]], l[1], r[1])
    L = [(u, z) for u in range(1, N) for z in range(N) if comp((u, z), (1, b))]
    R = [(v, z) for v in range(1, N) for z in range(N) if comp((1, a), (v, z))]
    if PLANT == 'place' and (a, b) == (1, 2):
        L = [(1 << t, 0) for t in range(n)]
        R = [(1 << t, 0) for t in range(n)]

        def comp(l, r):
            return True
    rows = [sum(1 << j for j, r in enumerate(R) if comp(l, r)) for l in L]
    cols = [sum(1 << i for i, l in enumerate(L) if comp(l, r)) for r in R]

    def refuted(aL, aR, depth):
        while True:
            nL = 0
            for i in bits(aL):
                if spans((R[j][0] for j in bits(rows[i] & aR)), n):
                    nL |= 1 << i
            nR = 0
            for j in bits(aR):
                if spans((L[i][0] for i in bits(cols[j] & nL)), n):
                    nR |= 1 << j
            if nL == aL and nR == aR:
                break
            aL, aR = nL, nR
        if not spans((L[i][0] for i in bits(aL)), n) or not spans((R[j][0] for j in bits(aR)), n):
            return True
        if depth == 0:
            return False
        order = sorted(range(1, N), key=lambda psi: sum(1 for i in bits(aL) if par(psi, L[i][0])))
        for psi in order:
            if all(refuted(aL, aR & rows[i], depth - 1) for i in bits(aL) if par(psi, L[i][0])):
                return True
        return False
    return refuted((1 << len(L)) - 1, (1 << len(R)) - 1, 2)


def all_pairs(n):
    return [(a, b) for a in range(1 << n) for b in range(1 << n) if sp2(1, a, b)]


def check_place():
    out = {}
    for s, k in ((4, 2), (3, 3)):
        MUL = [[bmul(s, k, x, y) for y in range(64)] for x in range(64)]
        pairs = all_pairs(6)
        if PLANT == 'place':
            pairs = [(1, 2)] + [p for p in pairs if p != (1, 2)][:5]
        out[(s, k)] = (len(pairs), [p for p in pairs if not no_placement(MUL, 6, *p)])
    M32 = [[bmul(3, 2, x, y) for y in range(32)] for x in range(32)]
    open32 = None
    for a in range(32):
        for b in range(32):
            if sp2(1, a, b) and not no_placement(M32, 5, a, b):
                open32 = (a, b)
                break
        if open32:
            break
    return out, open32


# ---------------------------------------------------------------- F. certificate lists in the Lean sources

def read_lean(*parts):
    with open(os.path.join(LEAN, *parts), encoding='utf-8') as f:
        return f.read()


def cert_pairs(text, name):
    m = re.search(r'def ' + name + r' : List \(Nat × Nat × PCert\) := \[(.*?)\]', text, re.S)
    if m is None:
        return None
    return [(int(a), int(b)) for a, b, c in re.findall(r'\((\d+), (\d+), (cert_\d+_\d+)\)', m.group(1))
            if c == 'cert_%s_%s' % (a, b)]


def check_certs():
    res = {}
    full = set(all_pairs(6))
    for name, path_ in (('certs42', ('Js2', 'D42.lean')), ('certs33', ('Jsk', 'D33.lean'))):
        pairs = cert_pairs(read_lean(*path_), name)
        if pairs is None:
            res[name] = (0, 0, None, False, 1)
            continue
        if PLANT == 'certs' and name == 'certs33':
            pairs = pairs[:-1]
        classes = {}
        for a, b in pairs:
            classes.setdefault(frozenset((a, b)), []).append((a, b))
        dups = sorted(tuple(sorted(v)) for v in classes.values() if len(v) > 1)
        covered = set()
        for a, b in pairs:
            covered |= {(a, b), (b, a)}
        bad = (len(pairs) != 96) + (len(classes) != 95) + (dups != [((0, 1), (1, 0))]) + (covered != full)
        bad += len(set(pairs)) != len(pairs)
        res[name] = (len(pairs), len(classes), dups, covered == full, bad)
    return res


# ---------------------------------------------------------------- fields

def gcd(a, b):
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


class GF:
    """F_p[x]/(f), f monic irreducible (coefficients from the constant term); elements are tuples."""

    def __init__(self, name, p, f):
        self.name, self.p, self.f, self.d = name, p, f, len(f) - 1
        self.size = p ** self.d
        self.zero = self.elem(0)
        self.one = self.elem(1)

    def elem(self, i):
        out = []
        for _ in range(self.d):
            out.append(i % self.p)
            i //= self.p
        return tuple(out)

    def add(self, a, b):
        return tuple((x + y) % self.p for x, y in zip(a, b))

    def neg(self, a):
        return tuple((-x) % self.p for x in a)

    def mul(self, a, b):
        r = [0] * (2 * self.d - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                r[i + j] += x * y
        for t in range(len(r) - 1, self.d - 1, -1):
            c = r[t] % self.p
            if c:
                for u in range(self.d + 1):
                    r[t - self.d + u] -= c * self.f[u]
        out = tuple(x % self.p for x in r[:self.d])
        if PLANT == 'field' and self.name == 'F4' and a == (0, 1) and b == (0, 1):
            out = (0, 1)
        return out

    def inv(self, a):
        for i in range(1, self.size):
            e = self.elem(i)
            if self.mul(a, e) == self.one:
                return e
        raise ValueError('no inverse')

    def elems(self):
        return [self.elem(i) for i in range(self.size)]


class QQ:
    """Rationals (numerator, denominator > 0) in lowest terms, integer arithmetic only."""
    name = 'Q'
    size = None
    zero = (0, 1)
    one = (1, 1)

    @staticmethod
    def norm(n, d):
        if d < 0:
            n, d = -n, -d
        g = gcd(n, d) or 1
        return (n // g, d // g)

    def add(self, a, b):
        return self.norm(a[0] * b[1] + b[0] * a[1], a[1] * b[1])

    def neg(self, a):
        return (-a[0], a[1])

    def mul(self, a, b):
        return self.norm(a[0] * b[0], a[1] * b[1])

    def inv(self, a):
        if a[0] == 0:
            raise ValueError('inverse of 0')
        return self.norm(a[1], a[0])

    def elem(self, i):
        if i == 0:
            return (0, 1)
        return ((i + 1) // 2 if i % 2 else -(i // 2), 1)

    def elems(self):
        return [self.elem(i) for i in range(9)] + [(1, 2), (-2, 3), (5, 7)]


F2, F3, F4, F5 = GF('F2', 2, [0, 1]), GF('F3', 3, [0, 1]), GF('F4', 2, [1, 1, 1]), GF('F5', 5, [0, 1])
F7, F8, F9, F16 = GF('F7', 7, [0, 1]), GF('F8', 2, [1, 1, 0, 1]), GF('F9', 3, [1, 0, 1]), GF('F16', 2, [1, 1, 0, 0, 1])
FIELDS = [F2, F3, F4, F5, F7, F8, F9, F16, QQ()]


def check_field(K):
    E = K.elems()
    bad = 0
    for a in E:
        bad += K.add(a, K.zero) != a or K.mul(a, K.one) != a or K.add(a, K.neg(a)) != K.zero
        if a != K.zero:
            bad += K.mul(a, K.inv(a)) != K.one
        for b in E:
            bad += K.add(a, b) != K.add(b, a) or K.mul(a, b) != K.mul(b, a)
            if a != K.zero and b != K.zero:
                bad += K.mul(a, b) == K.zero
            for c in E:
                bad += K.mul(K.mul(a, b), c) != K.mul(a, K.mul(b, c))
                bad += K.add(K.add(a, b), c) != K.add(a, K.add(b, c))
                bad += K.mul(K.add(a, b), c) != K.add(K.mul(a, c), K.mul(b, c))
    return bad + (K.one == K.zero)


# ---------------------------------------------------------------- G. witness tensors

def decode(K, c, n):
    out = []
    for _ in range(n):
        out.append(K.elem(c % K.size))
        c //= K.size
    return out


def tensor_bad(K, s, k, U, V, Z):
    n = s + k
    bad = 0
    for i in range(n):
        for j in range(n):
            r = jprodK(s, k, i, j)
            for l in range(n):
                acc = K.zero
                for t in range(len(U)):
                    acc = K.add(acc, K.mul(K.mul(U[t][i], V[t][j]), Z[t][l]))
                bad += acc != (K.one if r == l else K.zero)
    return bad


def check_coded(K, s, k, W):
    n = s + k
    U = [decode(K, c, n) for c in W[0]]
    V = [decode(K, c, n) for c in W[1]]
    Z = [decode(K, c, n) for c in W[2]]
    return tensor_bad(K, s, k, U, V, Z)


def check_w13(W):
    MUL = [[bmul(4, 2, x, y) for y in range(64)] for x in range(64)]
    bad = 0
    for x in range(64):
        for y in range(64):
            acc = 0
            for u, v, w in W:
                if par(u, x) and par(v, y):
                    acc ^= w
            bad += acc != MUL[x][y]
    return bad


def lean_list(text, name):
    m = re.search(r'def ' + name + r' : List Nat := \[([0-9, ]*)\]', text)
    return None if m is None else [int(x) for x in m.group(1).split(',') if x.strip()]


def check_json(fname, s, k):
    with open(os.path.join(HERE, fname), encoding='utf-8') as f:
        rec = json.load(f)
    K = GF('F%d' % rec['field_q'], rec['field_q'], [0, 1])
    terms = rec['terms']
    if PLANT == 'json' and fname.startswith('witness_j44'):
        terms = [list(t) for t in terms]
        terms[3] = [list(terms[3][0]), list(terms[3][1]), [(x + 1) % K.p for x in terms[3][2]]]
    U = [[K.elem(x % K.p) for x in t[0]] for t in terms]
    V = [[K.elem(x % K.p) for x in t[1]] for t in terms]
    Z = [[K.elem(x % K.p) for x in t[2]] for t in terms]
    ok_shape = rec['dim'] == s + k and len(terms) == rec['rank'] == 2 * (s + k)
    ok_shape = ok_shape and all(len(v) == s + k for t in terms for v in t)
    return tensor_bad(K, s, k, U, V, Z) + (not ok_shape), len(terms)


def check_witnesses():
    w13 = [list(t) for t in W13]
    w12 = [list(x) for x in W12]
    w7 = [list(x) for x in W7]
    if PLANT == 'witness':
        w13[5][2] ^= 4
    if PLANT == 'f4':
        w12[0][1] ^= 1
    if PLANT == 'f5':
        w7[2][0] += 1
    rows = {}
    rows['F2 J42 13'] = check_w13(w13) + (len(w13) != 13)
    rows['F4 J33 12'] = check_coded(F4, 3, 3, w12) + (len(w12[0]) != 12)
    rows['F5 J22 7'] = check_coded(F5, 2, 2, w7) + (len(w7[0]) != 7)
    rows['F2 J10 1'] = check_coded(F2, 1, 0, ([1], [1], [1]))
    rows['F5 J43 14'] = check_json('witness_j43_f5_r14.json', 4, 3)[0]
    rows['F7 J44 16'] = check_json('witness_j44_f7_r16.json', 4, 4)[0]
    # the lists in the Lean sources are the lists checked here
    t42, t33, t22 = read_lean('Js2', 'F2J42.lean'), read_lean('Jsk', 'F4J33.lean'), read_lean('Jsk', 'J22F5.lean')
    want13 = [[t[0] for t in W13], [t[1] for t in W13], [t[2] for t in W13]]
    lean = 0
    lean += [lean_list(t42, 'w13' + c) for c in 'uvw'] != want13
    lean += [lean_list(t33, 'w12' + c) for c in 'uvw'] != [list(x) for x in W12]
    lean += [lean_list(t22, 'w7' + c) for c in 'uvw'] != [list(x) for x in W7]
    rows['Lean lists'] = lean
    return rows


# ---------------------------------------------------------------- H. upper construction for J_{s,2}

def padd(K, p, q):
    r = [K.zero] * max(len(p), len(q))
    for i, a in enumerate(p):
        r[i] = K.add(r[i], a)
    for i, a in enumerate(q):
        r[i] = K.add(r[i], a)
    return r


def psm(K, c, p):
    return [K.mul(c, a) for a in p]


def pmul(K, p, q):
    r = [K.zero] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] = K.add(r[i + j], K.mul(a, b))
    return r


def coef(K, p, k):
    return p[k] if k < len(p) else K.zero


def peval(K, p, t):
    r = K.zero
    for a in reversed(p):
        r = K.add(K.mul(r, t), a)
    return r


def pdiv_lin(K, p, t):
    d = len(p) - 1
    q = [K.zero] * d
    acc = K.zero
    for i in range(d, 0, -1):
        acc = K.add(p[i], K.mul(acc, t))
        q[i - 1] = acc
    if K.add(p[0], K.mul(acc, t)) != K.zero:
        raise ValueError('nonzero remainder')
    return q


def upper_terms(K, s, pts):
    """2(s+2) terms for J_{s,2}, s = m + 3, interpolation at 2m nonzero points."""
    m = s - 3
    n = s + 2
    assert len(pts) == 2 * m
    one, zero = K.one, K.zero
    mone = K.neg(one)
    Pi = [one]
    for t in pts:
        Pi = pmul(K, Pi, [K.neg(t), one])
    i0 = K.inv(coef(K, Pi, 0))
    L1 = psm(K, i0, [zero] + Pi)
    L0 = psm(K, i0, padd(K, Pi, psm(K, K.neg(K.mul(coef(K, Pi, 1), i0)), [zero] + Pi)))
    H = [zero, zero] + Pi

    def ev(i):
        return [one if j == i else zero for j in range(n)]

    def comb(*pairs):
        v = [zero] * n
        for c, i in pairs:
            v[i] = K.add(v[i], c)
        return v

    jE, jF, jC, jT = s, s + 1, s - 1, s - 2

    def wv(low, e0, ex):
        return [low(k) for k in range(s)] + [e0, K.add(low(2), ex)]

    def cL(P):
        return lambda k: coef(K, P, k)

    def lin(a, P, b, Q):
        return lambda k: K.add(K.mul(a, coef(K, P, k)), K.mul(b, coef(K, Q, k)))

    two = K.add(one, one)

    def ind(k):
        return one if k == s - 1 else zero

    def z(k):
        return zero
    A1 = comb((one, 1), (mone, jE))
    A3 = comb((one, jF), (mone, 2))
    A01 = comb((one, 0), (one, 1), (mone, jE))
    A02 = comb((one, 0), (one, jE))
    T = [
        (ev(0), ev(0), wv(lin(one, L0, K.neg(two), L1), mone, zero)),
        (A1, A1, wv(lin(mone, L1, zero, L1), zero, mone)),
        (ev(jE), ev(jE), wv(lin(mone, L1, zero, L1), mone, one)),
        (A01, A01, wv(cL(L1), zero, zero)),
        (A02, A02, wv(cL(L1), one, zero)),
        (ev(0), A3, wv(z, zero, one)),
        (A3, ev(0), wv(z, zero, one)),
        (ev(jC), ev(0), wv(ind, zero, zero)),
        (ev(0), ev(jC), wv(ind, zero, zero)),
        (ev(jT), ev(jT), wv(cL(H), zero, zero)),
    ]
    for t in pts:
        Q = pdiv_lin(K, Pi, t)
        c = K.inv(K.mul(K.mul(t, t), peval(K, Q, t)))
        Lp = psm(K, c, [zero, zero] + Q)
        f = []
        pw = one
        for i in range(n):
            f.append(pw if i < s - 1 else zero)
            pw = K.mul(pw, t)
        T.append((f, f, wv(cL(Lp), zero, zero)))
    if PLANT == 'upper' and s == 6 and K.name == 'F7':
        u, v, w = T[3]
        T[3] = (u, v, [K.add(w[0], one)] + w[1:])
    return T


def check_j2_tensor(K, s, T):
    U = [t[0] for t in T]
    V = [t[1] for t in T]
    Z = [t[2] for t in T]
    return tensor_bad(K, s, 2, U, V, Z)


def pick_points(K, s):
    q = [K.elem(i) for i in range(2 * s - 5)]
    if K.zero in q:
        q.remove(K.zero)
    else:
        q = q[1:]
    return q


def check_upper():
    bad = cells = 0
    skipped = []
    for K in FIELDS:
        for s in range(3, 10):
            if K.size is not None and K.size < 2 * s - 5:
                skipped.append('%s/s=%d' % (K.name, s))
                continue
            T = upper_terms(K, s, pick_points(K, s))
            bad += (len(T) != 2 * (s + 2)) + check_j2_tensor(K, s, T)
            cells += 1
    Q = FIELDS[-1]
    for s in (4, 6, 9):
        pts = [Q.norm(-(i + 1), i + 2) for i in range(2 * s - 6)]
        T = upper_terms(Q, s, pts)
        bad += (len(T) != 2 * (s + 2)) + check_j2_tensor(Q, s, T)
        cells += 1
    return bad, cells, skipped


# ---------------------------------------------------------------- I. characteristic 2 collapse

def vec_mul(K, s, k, x, y):
    n = s + k
    out = [K.zero] * n
    for i in range(n):
        for j in range(n):
            r = jprodK(s, k, i, j)
            if r is not None:
                out[r] = K.add(out[r], K.mul(x[i], y[j]))
    return out


def check_char2():
    bad = cnt = 0
    for K in (F2, F4):
        E = K.elems()
        for k, free in ((3, 5), (4, 6)):
            for code in range(K.size ** free):
                c = decode(K, code, free)
                x = [K.zero, K.zero] + c
                if PLANT == 'char2' and K.name == 'F4' and k == 4 and code == 1:
                    x[1] = K.one
                sq = vec_mul(K, 4, k, x, x)
                bad += any(v != K.zero for v in sq)
                cnt += 1
        del E
    # control: over F_3 the element X^2 + e of J_{4,3} has square 2 e X^2 != 0
    x = [F3.zero, F3.zero, F3.one, F3.zero, F3.one, F3.zero, F3.zero]
    bad += all(v == F3.zero for v in vec_mul(F3, 4, 3, x, x))
    return bad, cnt


# ---------------------------------------------------------------- FloatOps

def float_ops():
    with open(os.path.abspath(__file__), encoding='utf-8') as f:
        tree = ast.parse(f.read())
    n = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ('fl' + 'oat', 'com' + 'plex'):
            n += 1
        if isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            n += 1
        if isinstance(node, ast.Name) and node.id in ('fl' + 'oat', 'com' + 'plex'):
            n += 1
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            mods = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module or '']
            if any(m.split('.')[0] in ('math', 'cmath', 'fractions', 'decimal', 'random', 'numpy') for m in mods):
                n += 1
    return n


# ---------------------------------------------------------------- main

def main():
    rows, bad, checks = [], 0, 0
    # A
    bA = cells = 0
    for s in range(1, SMAX + 1):
        for k in range(0, s + 1):
            bA += check_table(s, k)
            cells += 1
    bN, nN = check_nonassoc()
    bad += bA + bN
    checks += cells + nN
    rows.append('A tables J_{s,k}: %d cells (1<=s<=9, 0<=k<=s; model, comm, unit, assoc, k=2 rule) BAD %d; '
                'k=s+1 (2<=s<=8) not associative (%d cells) BAD %d' % (cells, bA, nN, bN))
    # B
    ok_s, ok_k, bB, cnt, neg = check_quot()
    bad += bB
    checks += cnt + neg
    rows.append('B quotient maps: %d (s-direction %d, k-direction %d) + %d hypothesis-violating cells fail: BAD %d'
                % (cnt, len(ok_s), len(ok_k), neg, bB))
    # C
    bC, tuples = check_chain(ok_s, ok_k)
    bad += bC
    checks += tuples
    rows.append('C Theorem M chains: %d tuples (s<=9), every step a map of row B: BAD %d' % (tuples, bC))
    # D
    bD, f2, low = check_reduce()
    bad += bD
    checks += f2 + low
    rows.append('D reductions: F_2 family %d cells -> (4,2)/(3,3); all-field floor %d cells -> (3,2)/(1,1) (s<70): BAD %d'
                % (f2, low, bD))
    # E
    res, open32 = check_place()
    bE = sum(len(found) for _, found in res.values()) + (open32 is None)
    bad += bE
    checks += sum(n for n, _ in res.values()) + 1
    rows.append('E F_2 no placement: J_{4,2} %d pairs (open %d), J_{3,3} %d pairs (open %d); control J_{3,2} open pair %s: BAD %d'
                % (res[(4, 2)][0], len(res[(4, 2)][1]), res[(3, 3)][0], len(res[(3, 3)][1]),
                   'none' if open32 is None else '%s' % (open32,), bE))
    # F
    cres = check_certs()
    bF = sum(r[4] for r in cres.values())
    bad += bF
    checks += 2
    rows.append('F Lean certificate lists: ' + '; '.join(
        '%s %d entries = %d swap classes, duplicate %s, covers 189: %s' % (
            nm, r[0], r[1], r[2], r[3]) for nm, r in sorted(cres.items())) + ': BAD %d' % bF)
    # G
    wres = check_witnesses()
    bG = sum(wres.values())
    bad += bG
    checks += len(wres)
    rows.append('G witnesses: ' + ', '.join('%s %d' % kv for kv in wres.items()) + ': BAD %d' % bG)
    # H
    bH, hc, skipped = check_upper()
    bad += bH
    checks += hc
    rows.append('H J_{s,2} 2(s+2)-term construction: %d cells (|K| >= 2s-5) BAD %d; outside the threshold %d cells'
                % (hc, bH, len(skipped)))
    # I
    bI, ic = check_char2()
    bad += bI
    checks += ic + 1
    rows.append('I char 2: w43/w44 square to 0 over F_2, F_4 (%d elements), control over F_3: BAD %d' % (ic, bI))
    # J
    bJ = sum(check_field(K) for K in FIELDS)
    bad += bJ
    checks += len(FIELDS)
    rows.append('J field laws (%d fields): BAD %d' % (len(FIELDS), bJ))
    fo = float_ops()
    for r in rows:
        print(r)
    print('CHECKS=%d' % checks)
    print('FloatOps=%d' % fo)
    print('BAD=%d' % bad)
    return 0 if (bad == 0 and fo == 0) else 1


PLANT_NAMES = ('table', 'quot', 'chain', 'reduce', 'place', 'certs', 'witness', 'f4', 'f5', 'json', 'upper',
               'char2', 'field')

if __name__ == '__main__':
    args = sys.argv[1:]
    if len(args) == 2 and args[0] == '--plant' and args[1] in PLANT_NAMES:
        PLANT = args[1]
        code = main()
        print('EXIT=%d' % code)
        sys.exit(code)
    if args == ['--force-fail']:
        missed = []
        for name in PLANT_NAMES:
            PLANT = name
            try:
                code = main()
            except Exception as e:
                print('PLANT %s exception: %s' % (name, e))
                code = 1
            print('PLANT %s -> %s' % (name, 'CAUGHT' if code != 0 else 'MISSED'))
            if code == 0:
                missed.append(name)
        PLANT = None
        print('PLANTS=%d MISSED=%d' % (len(PLANT_NAMES), len(missed)))
        print('EXIT=%d' % (3 if missed else 1))
        sys.exit(3 if missed else 1)
    if args:
        print(__doc__)
        sys.exit(2)
    code = main()
    print('EXIT=%d' % code)
    sys.exit(code)
