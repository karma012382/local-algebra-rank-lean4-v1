/-
  tools/AxiomScan.lean -- direct axiom scan of every declaration of the package.

  `#print axioms` reads a summary stored in the `.olean` files.  This tool does not use that summary:
  it starts from every declaration of every module whose name begins with `LocalAlgebraRank` (or with
  the first component of an extra root module given on the command line), and follows the constants
  used by types, values, constructors and recursor rules until nothing new appears.  Every axiom
  reached is reported (`sorryAx`, `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`,
  ... -- the allowed list is empty).

  Usage:  lake env lean --run tools/AxiomScan.lean NAMES_OUT TOPS_OUT ROOT_MODULE [ROOT_MODULE ...]

  NAMES_OUT receives every safe declaration of the package (one per line), TOPS_OUT the safe
  declarations that no other safe declaration of the package uses (exporting the tops exports
  everything).  Compiler auxiliaries `X._unsafe_rec` / `X._impl` of a safe `X` are counted as `aux`
  and left out.  Last line:
    SCAN modules=.. decls=.. theorems=.. aux=.. reach=.. axioms=.. tops=.. bad=..
  Exit code 0 iff bad = 0.
-/
import Lean
open Lean

/-- Constants used directly by one declaration. -/
def direct : ConstantInfo → Array Name
  | .axiomInfo v => v.type.getUsedConstants
  | .quotInfo v => v.type.getUsedConstants
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray ++ v.all.toArray
  | .ctorInfo v => v.type.getUsedConstants.push v.induct
  | .recInfo v => v.rules.foldl (fun a r => (a ++ r.rhs.getUsedConstants).push r.ctor)
      (v.type.getUsedConstants ++ v.all.toArray)

/-- Every constant reachable from `start`; an unknown constant is an error. -/
partial def closure (env : Environment) (start : List Name) : Except Name NameSet :=
  let rec go : List Name → NameSet → Except Name NameSet
    | [], seen => .ok seen
    | c :: rest, seen =>
      if seen.contains c then go rest seen
      else match env.find? c with
        | none => .error c
        | some ci => go ((direct ci).toList ++ rest) (seen.insert c)
  go start {}

def isAxiom (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.axiomInfo _) => true
  | _ => false

/-- `X._unsafe_rec` / `X._impl` made by the compiler for a safe declaration `X`. -/
def isAux (env : Environment) : Name → Bool
  | .str p s => (s == "_unsafe_rec" || s == "_impl") && match env.find? p with
    | some ci => !ci.isUnsafe && !ci.isPartial
    | none => false
  | _ => false

def main (args : List String) : IO UInt32 := do
  let namesFile :: topsFile :: roots := args
    | do IO.eprintln "usage: NAMES_OUT TOPS_OUT ROOT_MODULE [ROOT_MODULE ...]"; return 2
  if roots.isEmpty then
    IO.eprintln "usage: NAMES_OUT TOPS_OUT ROOT_MODULE [ROOT_MODULE ...]"; return 2
  initSearchPath (← findSysroot)
  let env ← importModules (roots.map fun r => ({ module := r.toName } : Import)).toArray {}
  let prefixes : List Name := `LocalAlgebraRank :: roots.map (fun r => r.toName.getRoot)
  let mut decls : Array Name := #[]
  let mut mods := 0
  for (m, i) in env.header.moduleNames.zipIdx do
    if prefixes.contains m.getRoot then
      mods := mods + 1
      decls := decls ++ env.header.moduleData[i]!.constNames
  let mut bad := 0
  let mut thms := 0
  let mut aux := 0
  let mut safe : Array Name := #[]
  for c in decls do
    let some ci := env.find? c | do
      bad := bad + 1
      IO.println s!"BAD missing {c}"
      continue
    if ci.isTheorem then thms := thms + 1
    if ci.isUnsafe || ci.isPartial then
      if isAux env c then
        aux := aux + 1
      else
        bad := bad + 1
        IO.println s!"BAD unsafe {c}"
    else
      safe := safe.push c
      match ci with
      | .axiomInfo _ =>
        bad := bad + 1
        IO.println s!"BAD axiom-declaration {c}"
      | .opaqueInfo _ =>
        bad := bad + 1
        IO.println s!"BAD opaque {c}"
      | _ => pure ()
  let mut reach := 0
  let mut axioms := 0
  match closure env safe.toList with
  | .error c =>
    bad := bad + 1
    IO.println s!"BAD unknown-constant {c}"
  | .ok seen =>
    reach := seen.toList.length
    for c in seen.toList do
      if isAxiom env c then
        axioms := axioms + 1
        bad := bad + 1
        IO.println s!"BAD axiom {c}"
      if (env.find? c).any (fun ci => ci.isUnsafe || ci.isPartial) then
        bad := bad + 1
        IO.println s!"BAD safe-code-reaches-unsafe {c}"
  -- tops: safe declarations of the package used by no other safe declaration of the package
  let safeSet : NameSet := safe.foldl (fun s c => s.insert c) {}
  let mut used : NameSet := {}
  for c in safe do
    if let some ci := env.find? c then
      for d in direct ci do
        if d != c && safeSet.contains d then used := used.insert d
  let tops := safe.filter (fun c => !used.contains c)
  IO.FS.writeFile namesFile (String.intercalate "\n" (safe.toList.map toString) ++ "\n")
  IO.FS.writeFile topsFile (String.intercalate "\n" (tops.toList.map toString) ++ "\n")
  IO.println s!"SCAN modules={mods} decls={decls.size} theorems={thms} aux={aux} reach={reach} axioms={axioms} tops={tops.size} bad={bad}"
  return if bad == 0 then 0 else 1
