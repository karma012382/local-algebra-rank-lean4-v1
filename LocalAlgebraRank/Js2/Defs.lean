/-!
# `LocalAlgebraRank.Js2.Defs`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.Js2

class Field' (K : Type) extends Add K, Mul K, Neg K, Sub K where
  zero : K
  one : K
  inv : K → K
  isZ : K → Bool
  add_comm : ∀ a b : K, a + b = b + a
  add_assoc : ∀ a b c : K, a + b + c = a + (b + c)
  zero_add : ∀ a : K, zero + a = a
  neg_add : ∀ a : K, -a + a = zero
  sub_eq : ∀ a b : K, a - b = a + -b
  mul_comm : ∀ a b : K, a * b = b * a
  mul_assoc : ∀ a b c : K, a * b * c = a * (b * c)
  one_mul : ∀ a : K, one * a = a
  add_mul : ∀ a b c : K, (a + b) * c = a * c + b * c
  isZ_true : ∀ a : K, isZ a = true → a = zero
  mul_inv : ∀ a : K, isZ a = false → a * inv a = one
  one_ne_zero : one ≠ zero

def natF {K : Type} [Field' K] : Nat → K
  | 0 => Field'.zero
  | 1 => Field'.one
  | n+2 => natF (n+1) + Field'.one

instance instOfNatField {K : Type} [Field' K] (n : Nat) : OfNat K n := ⟨natF n⟩

def fsum {K : Type} [Field' K] : {n : Nat} → (Fin n → K) → K
  | 0, _ => 0
  | _+1, f => f ⟨0, Nat.succ_pos _⟩ + fsum (fun i => f i.succ)

def dot {K : Type} [Field' K] {n : Nat} (u x : Fin n → K) : K := fsum (fun i => u i * x i)

def jprod (s i j : Nat) : Option Nat :=
  if s ≤ i then
    (if s ≤ j then none
     else if (i - s) + j < 2 then some (s + ((i - s) + j)) else none)
  else
    (if s ≤ j then (if i + (j - s) < 2 then some (s + (i + (j - s))) else none)
     else if i + j < s then some (i + j) else none)

def jcoef (s i j k : Nat) : Bool :=
  match jprod s i j with
  | some l => Nat.beq l k
  | none => false

def jT (K : Type) [Field' K] (s : Nat) (i j k : Fin (s+2)) : K :=
  if jcoef s i.val j.val k.val = true then 1 else 0

def mulJ (K : Type) [Field' K] (s : Nat) (x y : Fin (s+2) → K) (k : Fin (s+2)) : K :=
  fsum (fun i => fsum (fun j => x i * y j * jT K s i j k))

def BilinRankLE {K : Type} [Field' K] {n : Nat} (μ : (Fin n → K) → (Fin n → K) → Fin n → K) (r : Nat) : Prop :=
  ∃ (u v w : Fin r → Fin n → K), ∀ x y k, μ x y k = fsum (fun t => dot (u t) x * dot (v t) y * w t k)

def ExactBilinRank {K : Type} [Field' K] {n : Nat} (μ : (Fin n → K) → (Fin n → K) → Fin n → K) (r : Nat) : Prop :=
  BilinRankLE μ r ∧ ∀ r', BilinRankLE μ r' → r ≤ r'

inductive F2 where
  | e0
  | e1

namespace F2

def add : F2 → F2 → F2
  | e0, b => b
  | e1, e0 => e1
  | e1, e1 => e0

def mul : F2 → F2 → F2
  | e0, _ => e0
  | e1, b => b

def isZ : F2 → Bool
  | e0 => true
  | e1 => false

theorem e1_ne_e0 : e1 ≠ e0 := fun h => F2.noConfusion h

end F2

instance : Field' F2 where
  add := F2.add
  mul := F2.mul
  neg := fun a => a
  sub := F2.add
  zero := F2.e0
  one := F2.e1
  inv := fun a => a
  isZ := F2.isZ
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  neg_add := by intro a; cases a <;> rfl
  sub_eq := by intro a b; cases a <;> cases b <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  add_mul := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  isZ_true := by
    intro a h
    cases a with
    | e0 => rfl
    | e1 => exact Bool.noConfusion h
  mul_inv := by
    intro a h
    cases a with
    | e0 => exact Bool.noConfusion h
    | e1 => rfl
  one_ne_zero := F2.e1_ne_e0

end LocalAlgebraRank.Js2
