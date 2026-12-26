import LocalAlgebraRank.Js2.Defs

/-!
# `LocalAlgebraRank.J4k.Defs`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.J4k
open LocalAlgebraRank.Js2

def jprodK (s k i j : Nat) : Option Nat :=
  if s ≤ i then (if s ≤ j then none else if (i - s) + j < k then some (s + ((i - s) + j)) else none)
  else (if s ≤ j then (if i + (j - s) < k then some (s + (i + (j - s))) else none)
   else if i + j < s then some (i + j) else none)

def jcoefK (s k i j l : Nat) : Bool :=
  match jprodK s k i j with
  | some m => Nat.beq m l
  | none => false

def jTK (K : Type) [Field' K] (s k : Nat) (i j l : Fin (s+k)) : K :=
  if jcoefK s k i.val j.val l.val = true then 1 else 0

def mulJK (K : Type) [Field' K] (s k : Nat) (x y : Fin (s+k) → K) (l : Fin (s+k)) : K :=
  fsum (fun i => fsum (fun j => x i * y j * jTK K s k i j l))

def mulJ43 (K : Type) [Field' K] : (Fin 7 → K) → (Fin 7 → K) → Fin 7 → K := mulJK K 4 3

def mulJ44 (K : Type) [Field' K] : (Fin 8 → K) → (Fin 8 → K) → Fin 8 → K := mulJK K 4 4

end LocalAlgebraRank.J4k
