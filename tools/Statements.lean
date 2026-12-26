/-
  tools/Statements.lean -- print the public statements and every definition they depend on.

  Starting from the types of the given theorems, the tool follows the definitions of the package
  (values of `def`s, constructors of `inductive`s and structures; proofs of theorems are not
  followed).  Output is sorted by name, so it is the same on every run; `verify.py` compares it with
  `STATEMENTS.txt`.  The tool also reports every such definition that is not in the module given
  first (`OUTSIDE`): for the public module this must be 0, i.e. the statements can be read in
  `LocalAlgebraRank/PublicTheorem.lean` alone, on top of Lean's core library.

  Usage:  lake env lean --run tools/Statements.lean MODULE THEOREM [THEOREM ...]
  Last line:  STATEMENTS definitions=.. def=.. inductive=.. theorems=.. outside=..
-/
import Lean
open Lean Meta

def inPackage (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i => (env.header.moduleNames[i.toNat]!).getRoot == `LocalAlgebraRank
  | none => false

def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- Definitions and inductive types of the package reached from `start` (theorems are not followed). -/
partial def meaning (env : Environment) (start : Array Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  let mut stack := start
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c || !inPackage env c then continue
    seen := seen.insert c
    match env.find? c with
    | some (.defnInfo v) =>
      out := out.push c
      stack := stack ++ v.type.getUsedConstants ++ v.value.getUsedConstants
    | some (.inductInfo v) =>
      out := out.push c
      stack := stack ++ v.type.getUsedConstants
      for k in v.ctors do
        if let some ci := env.find? k then stack := stack ++ ci.type.getUsedConstants
    | some (.ctorInfo v) => stack := stack.push v.induct
    | some (.recInfo v) => stack := stack ++ v.all.toArray
    | some (.opaqueInfo _) => out := out.push c
    | some (.axiomInfo _) => out := out.push c
    | _ => pure ()
  return out

def line (e : Expr) : MetaM String := do
  let f ← ppExpr e
  return f.pretty (width := 100)

def report (mod : Name) (names : Array Name) : MetaM Nat := do
  let env ← getEnv
  let mut start : Array Name := #[]
  for c in names do
    match env.find? c with
    | some (.thmInfo v) => start := start ++ v.type.getUsedConstants
    | _ => throwError "not a theorem: {c}"
  let defs := (meaning env start).qsort (fun a b => a.toString < b.toString)
  let mut nDef := 0
  let mut nInd := 0
  let mut outside := 0
  for c in defs do
    match env.find? c with
    | some (.defnInfo _) => nDef := nDef + 1
    | some (.inductInfo _) => nInd := nInd + 1
    | _ => pure ()
  IO.println s!"== definitions {defs.size} (def {nDef}, inductive {nInd}) =="
  for c in defs do
    if moduleOf env c != mod then
      outside := outside + 1
      IO.println s!"OUTSIDE {c} {moduleOf env c}"
    match env.find? c with
    | some (.defnInfo v) =>
      IO.println s!"def {c} : {← line v.type} :=\n  {← line v.value}\n"
    | some (.inductInfo v) =>
      IO.println s!"inductive {c} : {← line v.type}"
      for k in v.ctors do
        if let some ci := env.find? k then IO.println s!"  | {k} : {← line ci.type}"
      IO.println ""
    | some ci => IO.println s!"OTHER {c} : {← line ci.type}\n"
    | none => pure ()
  IO.println s!"== theorems {names.size} =="
  for c in names do
    if let some ci := env.find? c then IO.println s!"theorem {c} : {← line ci.type}\n"
  IO.println s!"STATEMENTS definitions={defs.size} def={nDef} inductive={nInd} theorems={names.size} outside={outside}"
  return outside + (defs.size - nDef - nInd)

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | m :: names@(_ :: _) =>
    let env ← importModules #[{ module := m.toName : Import }] {}
    let ctx : Core.Context := { fileName := "<statements>", fileMap := default, maxRecDepth := 10000 }
    let act := (report m.toName (names.map String.toName).toArray).run'
    let (bad, _) ← act.toIO ctx { env }
    return if bad == 0 then 0 else 1
  | _ => IO.eprintln "usage: MODULE THEOREM [THEOREM ...]"; return 2
