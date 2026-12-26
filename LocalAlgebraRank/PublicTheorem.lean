import LocalAlgebraRank.Js2.Main
import LocalAlgebraRank.J4k.Main
import LocalAlgebraRank.Jsk.Main

/-!
# Public statements of the `LocalAlgebraRank` package

This file is meant to be read on its own. Section 1 defines, from scratch and without any
library, every object that occurs in the main statements: fields, the local algebras
`J_{s,k} = K[X, ε]/(X^s, ε², X^k ε)`, their multiplication maps, bilinear rank, and the
concrete fields `F2`, `F4`, `F5`, `F7`. Section 3 states the main theorems about these
definitions. Section 2 only connects these public definitions to the internal development
(the other modules of the package) and is not needed to understand any statement.

The statement closure of every theorem in Section 3 consists of declarations of this file
and Lean core only; `verify.py` checks this, locks the statements, and checks that no
declaration of the package depends on any axiom.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank

/-! ## 1. Definitions -/

/-- A field: commutative ring laws, a decidable zero test `isZ`, inverses of nonzero
elements, and `1 ≠ 0`. There is no restriction on the characteristic or the size. -/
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

/-- The numerals `0, 1, 1 + 1, …` of a field. -/
def natF {K : Type} [Field' K] : Nat → K
  | 0 => Field'.zero
  | 1 => Field'.one
  | n+2 => natF (n+1) + Field'.one

instance instOfNatField {K : Type} [Field' K] (n : Nat) : OfNat K n := ⟨natF n⟩

/-- `fsum f = f 0 + f 1 + … + f (n-1)`. -/
def fsum {K : Type} [Field' K] : {n : Nat} → (Fin n → K) → K
  | 0, _ => 0
  | _+1, f => f ⟨0, Nat.succ_pos _⟩ + fsum (fun i => f i.succ)

/-- `dot u x = Σ_i u_i x_i`; every linear form `K^n → K` has this shape. -/
def dot {K : Type} [Field' K] {n : Nat} (u x : Fin n → K) : K := fsum (fun i => u i * x i)

/-! ### The algebras `J_{s,k}`

Basis of `J_{s,k}` (dimension `n = s + k`): index `t < s` is `X^t`, index `s + t` (`t < k`)
is `ε X^t`. Relations: `X^s = 0`, `ε² = 0`, `X^k ε = 0`. -/

/-- Product of two basis vectors of `J_{s,k}` (`none` means `0`). -/
def jprodK (s k i j : Nat) : Option Nat :=
  if s ≤ i then (if s ≤ j then none else if (i - s) + j < k then some (s + ((i - s) + j)) else none)
  else (if s ≤ j then (if i + (j - s) < k then some (s + (i + (j - s))) else none)
   else if i + j < s then some (i + j) else none)

/-- Structure constant `[e_i e_j = e_l]` of `J_{s,k}`. -/
def jcoefK (s k i j l : Nat) : Bool :=
  match jprodK s k i j with
  | some m => Nat.beq m l
  | none => false

/-- Structure tensor of `J_{s,k}` (entries `0` and `1`). -/
def jTK (K : Type) [Field' K] (s k : Nat) (i j l : Fin (s+k)) : K :=
  if jcoefK s k i.val j.val l.val = true then 1 else 0

/-- Multiplication of `J_{s,k}` in coordinates: `(x y)_l = Σ_i Σ_j x_i y_j T_{ijl}`. -/
def mulJK (K : Type) [Field' K] (s k : Nat) (x y : Fin (s+k) → K) (l : Fin (s+k)) : K :=
  fsum (fun i => fsum (fun j => x i * y j * jTK K s k i j l))

/-- Product of two basis vectors of `J_{s,2} = K[X, ε]/(X^s, ε², X² ε)` (own table). -/
def jprod (s i j : Nat) : Option Nat :=
  if s ≤ i then
    (if s ≤ j then none
     else if (i - s) + j < 2 then some (s + ((i - s) + j)) else none)
  else
    (if s ≤ j then (if i + (j - s) < 2 then some (s + (i + (j - s))) else none)
     else if i + j < s then some (i + j) else none)

/-- Structure constant of `J_{s,2}`. -/
def jcoef (s i j k : Nat) : Bool :=
  match jprod s i j with
  | some l => Nat.beq l k
  | none => false

/-- Structure tensor of `J_{s,2}`. -/
def jT (K : Type) [Field' K] (s : Nat) (i j k : Fin (s+2)) : K :=
  if jcoef s i.val j.val k.val = true then 1 else 0

/-- Multiplication of `J_{s,2}` (dimension `s + 2`). -/
def mulJ (K : Type) [Field' K] (s : Nat) (x y : Fin (s+2) → K) (k : Fin (s+2)) : K :=
  fsum (fun i => fsum (fun j => x i * y j * jT K s i j k))

/-! ### Bilinear rank -/

/-- `BilinRankLE μ r`: there are `u, v, w` with `μ x y = Σ_{t<r} (u_t·x)(v_t·y) w_t`
for all `x, y` (checked coordinatewise). -/
def BilinRankLE {K : Type} [Field' K] {n : Nat} (μ : (Fin n → K) → (Fin n → K) → Fin n → K) (r : Nat) : Prop :=
  ∃ (u v w : Fin r → Fin n → K), ∀ x y k, μ x y k = fsum (fun t => dot (u t) x * dot (v t) y * w t k)

/-- The bilinear rank of `μ` is exactly `r`. -/
def ExactBilinRank {K : Type} [Field' K] {n : Nat} (μ : (Fin n → K) → (Fin n → K) → Fin n → K) (r : Nat) : Prop :=
  BilinRankLE μ r ∧ ∀ r', BilinRankLE μ r' → r ≤ r'

/-! ### Notions used by the placement lemma `lemma3` -/

/-- The bilinear map of a structure tensor `T`. -/
def bilT {K : Type} [Field' K] {N : Nat} (T : Fin N → Fin N → Fin N → K) (x y : Fin N → K) (k : Fin N) : K :=
  fsum (fun i => fsum (fun j => x i * y j * T i j k))

/-- An explicit `r`-term decomposition `μ x y = Σ_{t<r} (u_t·x)(v_t·y) w_t`. -/
def Decomp {K : Type} [Field' K] {n r : Nat} (μ : (Fin n → K) → (Fin n → K) → Fin n → K)
    (u v w : Fin r → Fin n → K) : Prop :=
  ∀ x y k, μ x y k = fsum (fun t => dot (u t) x * dot (v t) y * w t k)

/-- Matrix times vector. -/
def mv {K : Type} [Field' K] {a b : Nat} (M : Fin a → Fin b → K) (x : Fin b → K) : Fin a → K :=
  fun i => dot (M i) x

/-- Associativity of the product `bilT T`. -/
def Assoc {K : Type} [Field' K] {N : Nat} (T : Fin N → Fin N → Fin N → K) : Prop :=
  ∀ x y z k, bilT T (bilT T x y) z k = bilT T x (bilT T y z) k

/-- `e` is a two-sided unit of `bilT T`. -/
def UnitE {K : Type} [Field' K] {N : Nat} (T : Fin N → Fin N → Fin N → K) (e : Fin N → K) : Prop :=
  (∀ x k, bilT T e x k = x k) ∧ (∀ x k, bilT T x e k = x k)

/-- Commutative local algebra data: `A = (K^N, bilT T)` is associative, commutative and
unital with unit `e`; `θ` is the (multiplicative) residue map `A → A/m = K` with `θ(e) = 1`;
elements with `θ x ≠ 0` are invertible; and the columns of `E` form a basis of the maximal
ideal `m = ker θ` (so `dim m = d`, `dim A = N`). -/
structure CAlg {K : Type} [Field' K] {N d : Nat} (T : Fin N → Fin N → Fin N → K) (e θ : Fin N → K)
    (E : Fin N → Fin d → K) : Prop where
  hA : Assoc T
  hC : ∀ x y k, bilT T x y k = bilT T y x k
  hU : UnitE T e
  hθe : dot θ e = 1
  hθm : ∀ x y, dot θ (bilT T x y) = dot θ x * dot θ y
  hinv : ∀ x, dot θ x ≠ 0 → ∃ x', ∀ k, bilT T x' x k = e k
  hEθ : ∀ z, dot θ (mv E z) = 0
  hEi : ∀ z, (∀ l, mv E z l = 0) → ∀ j, z j = 0
  hEs : ∀ x, dot θ x = 0 → ∃ z, ∀ l, x l = mv E z l

/-- A "placement" (the configuration of Lysikov's `2n` criterion): two bases `U_k`, `V_l` of
`A` containing the unit (`U_{k0} = V_{l0} = e`) and vectors `Z1_k`, `Z2_l` such that every
product `U_k V_l` lies in the span of `Z1_k` and `Z2_l`. -/
def Plc {K : Type} [Field' K] {N : Nat} (T : Fin N → Fin N → Fin N → K) (e : Fin N → K) : Prop :=
  ∃ (U V Z1 Z2 : Fin N → Fin N → K) (k0 l0 : Fin N),
    (∀ q, U k0 q = e q) ∧ (∀ q, V l0 q = e q) ∧
    (∀ φ : Fin N → K, (∀ k, dot φ (U k) = 0) → ∀ i, φ i = 0) ∧
    (∀ φ : Fin N → K, (∀ l, dot φ (V l) = 0) → ∀ i, φ i = 0) ∧
    (∀ k l, ∃ c c' : K, ∀ q, bilT T (U k) (V l) q = c * Z1 k q + c' * Z2 l q)

/-! ### Squares in characteristic 2 -/

/-- `a2 X² + a3 X³ + c0 ε + c1 εX + c2 εX²` in `J_{4,3}` (basis `1, X, X², X³, ε, εX, εX²`). -/
def w43 {K : Type} [Field' K] (a2 a3 c0 c1 c2 : K) : Fin 7 → K := fun l =>
  if l.val = 0 then 0 else if l.val = 1 then 0 else if l.val = 2 then a2 else if l.val = 3 then a3
  else if l.val = 4 then c0 else if l.val = 5 then c1 else c2

/-- `a2 X² + a3 X³ + c0 ε + c1 εX + c2 εX² + c3 εX³` in `J_{4,4}`. -/
def w44 {K : Type} [Field' K] (a2 a3 c0 c1 c2 c3 : K) : Fin 8 → K := fun l =>
  if l.val = 0 then 0 else if l.val = 1 then 0 else if l.val = 2 then a2 else if l.val = 3 then a3
  else if l.val = 4 then c0 else if l.val = 5 then c1 else if l.val = 6 then c2 else c3

/-- The unit `1 = e_0` of `J_{s,k}`. -/
def oneJ {K : Type} [Field' K] {n : Nat} : Fin n → K := fun i => if i.val = 0 then 1 else 0

/-! ### Concrete fields -/

/-- The field with two elements, by tables. -/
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

theorem add_comm' : ∀ a b : F2, add a b = add b a := by intro a b; cases a <;> cases b <;> rfl
theorem add_assoc' : ∀ a b c : F2, add (add a b) c = add a (add b c) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem zero_add' : ∀ a : F2, add e0 a = a := by intro a; cases a <;> rfl
theorem neg_add' : ∀ a : F2, add a a = e0 := by intro a; cases a <;> rfl
theorem mul_comm' : ∀ a b : F2, mul a b = mul b a := by intro a b; cases a <;> cases b <;> rfl
theorem mul_assoc' : ∀ a b c : F2, mul (mul a b) c = mul a (mul b c) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem one_mul' : ∀ a : F2, mul e1 a = a := by intro a; cases a <;> rfl
theorem add_mul' : ∀ a b c : F2, mul (add a b) c = add (mul a c) (mul b c) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem isZ_true' : ∀ a : F2, isZ a = true → a = e0 := by
  intro a h
  cases a with
  | e0 => rfl
  | e1 => exact Bool.noConfusion h
theorem mul_inv' : ∀ a : F2, isZ a = false → mul a a = e1 := by
  intro a h
  cases a with
  | e0 => exact Bool.noConfusion h
  | e1 => rfl
theorem one_ne_zero' : e1 ≠ e0 := fun h => F2.noConfusion h

end F2

instance instF2 : Field' F2 where
  add := F2.add
  mul := F2.mul
  neg := fun a => a
  sub := F2.add
  zero := F2.e0
  one := F2.e1
  inv := fun a => a
  isZ := F2.isZ
  add_comm := F2.add_comm'
  add_assoc := F2.add_assoc'
  zero_add := F2.zero_add'
  neg_add := F2.neg_add'
  sub_eq := fun _ _ => rfl
  mul_comm := F2.mul_comm'
  mul_assoc := F2.mul_assoc'
  one_mul := F2.one_mul'
  add_mul := F2.add_mul'
  isZ_true := F2.isZ_true'
  mul_inv := F2.mul_inv'
  one_ne_zero := F2.one_ne_zero'

/-- The field with four elements `F_2[w]/(w² + w + 1)`: `z = 0`, `o = 1`, `w`, `w1 = w + 1`. -/
inductive F4 where
  | z
  | o
  | w
  | w1

namespace F4

def add : F4 → F4 → F4
  | z, b => b
  | o, z => o
  | o, o => z
  | o, w => w1
  | o, w1 => w
  | w, z => w
  | w, o => w1
  | w, w => z
  | w, w1 => o
  | w1, z => w1
  | w1, o => w
  | w1, w => o
  | w1, w1 => z

def mul : F4 → F4 → F4
  | z, _ => z
  | o, b => b
  | w, z => z
  | w, o => w
  | w, w => w1
  | w, w1 => o
  | w1, z => z
  | w1, o => w1
  | w1, w => o
  | w1, w1 => w

def inv : F4 → F4
  | z => z
  | o => o
  | w => w1
  | w1 => w

def isZ : F4 → Bool
  | z => true
  | o => false
  | w => false
  | w1 => false

theorem add_comm' : ∀ a b : F4, add a b = add b a := by intro a b; cases a <;> cases b <;> rfl
theorem add_assoc' : ∀ a b c : F4, add (add a b) c = add a (add b c) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem zero_add' : ∀ a : F4, add z a = a := by intro a; cases a <;> rfl
theorem neg_add' : ∀ a : F4, add a a = z := by intro a; cases a <;> rfl
theorem mul_comm' : ∀ a b : F4, mul a b = mul b a := by intro a b; cases a <;> cases b <;> rfl
theorem mul_assoc' : ∀ a b c : F4, mul (mul a b) c = mul a (mul b c) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem one_mul' : ∀ a : F4, mul o a = a := by intro a; cases a <;> rfl
theorem add_mul' : ∀ a b c : F4, mul (add a b) c = add (mul a c) (mul b c) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem isZ_true' : ∀ a : F4, isZ a = true → a = z := by
  intro a h
  cases a with
  | z => rfl
  | o => exact Bool.noConfusion h
  | w => exact Bool.noConfusion h
  | w1 => exact Bool.noConfusion h
theorem mul_inv' : ∀ a : F4, isZ a = false → mul a (inv a) = o := by
  intro a h
  cases a with
  | z => exact Bool.noConfusion h
  | o => rfl
  | w => rfl
  | w1 => rfl
theorem one_ne_zero' : o ≠ z := fun h => F4.noConfusion h

end F4

instance instF4 : Field' F4 where
  add := F4.add
  mul := F4.mul
  neg := fun a => a
  sub := F4.add
  zero := F4.z
  one := F4.o
  inv := F4.inv
  isZ := F4.isZ
  add_comm := F4.add_comm'
  add_assoc := F4.add_assoc'
  zero_add := F4.zero_add'
  neg_add := F4.neg_add'
  sub_eq := fun _ _ => rfl
  mul_comm := F4.mul_comm'
  mul_assoc := F4.mul_assoc'
  one_mul := F4.one_mul'
  add_mul := F4.add_mul'
  isZ_true := F4.isZ_true'
  mul_inv := F4.mul_inv'
  one_ne_zero := F4.one_ne_zero'
/-- The field `ℤ/5`, carried by `Fin 5` (arithmetic modulo 5). -/
def F5 : Type := Fin 5

namespace F5

def val (a : F5) : Nat := Fin.val (n := 5) a
def mk (v : Nat) : F5 := ⟨v % 5, Nat.mod_lt _ (Nat.succ_pos 4)⟩
def add (a b : F5) : F5 := mk (val a + val b)
def mul (a b : F5) : F5 := mk (val a * val b)
def neg (a : F5) : F5 := mk (5 - val a)
/-- `a⁻¹ = a^3` for `a ≠ 0` (Fermat). -/
def inv (a : F5) : F5 := mk (val a * val a * val a)
def isZ (a : F5) : Bool := Nat.beq (val a) 0
def eqB (a b : F5) : Bool := Nat.beq (val a) (val b)

theorem eq_of_eqB {a b : F5} (h : eqB a b = true) : a = b :=
  Fin.eq_of_val_eq (Nat.eq_of_beq_eq_true h)
theorem add_comm' : ∀ a b : F5, add a b = add b a := fun a b => by
  have H : Foundations.allFin 5 (fun a => Foundations.allFin 5 (fun b => eqB (add a b) (add b a))) = true := rfl
  exact eq_of_eqB ((Foundations.allFin_sound (Foundations.allFin_sound H a) b) : eqB (add a b) (add b a) = true)

theorem add_assoc' : ∀ a b c : F5, add (add a b) c = add a (add b c) := fun a b c => by
  have H : Foundations.allFin 5 (fun a => Foundations.allFin 5 (fun b => Foundations.allFin 5 (fun c => eqB (add (add a b) c) (add a (add b c))))) = true := rfl
  exact eq_of_eqB ((Foundations.allFin_sound (Foundations.allFin_sound (Foundations.allFin_sound H a) b) c) : eqB (add (add a b) c) (add a (add b c)) = true)

theorem zero_add' : ∀ a : F5, add (mk 0) a = a := fun a => by
  have H : Foundations.allFin 5 (fun a => eqB (add (mk 0) a) (a)) = true := rfl
  exact eq_of_eqB ((Foundations.allFin_sound H a) : eqB (add (mk 0) a) (a) = true)

theorem neg_add' : ∀ a : F5, add (neg a) a = mk 0 := fun a => by
  have H : Foundations.allFin 5 (fun a => eqB (add (neg a) a) (mk 0)) = true := rfl
  exact eq_of_eqB ((Foundations.allFin_sound H a) : eqB (add (neg a) a) (mk 0) = true)

theorem mul_comm' : ∀ a b : F5, mul a b = mul b a := fun a b => by
  have H : Foundations.allFin 5 (fun a => Foundations.allFin 5 (fun b => eqB (mul a b) (mul b a))) = true := rfl
  exact eq_of_eqB ((Foundations.allFin_sound (Foundations.allFin_sound H a) b) : eqB (mul a b) (mul b a) = true)

theorem mul_assoc' : ∀ a b c : F5, mul (mul a b) c = mul a (mul b c) := fun a b c => by
  have H : Foundations.allFin 5 (fun a => Foundations.allFin 5 (fun b => Foundations.allFin 5 (fun c => eqB (mul (mul a b) c) (mul a (mul b c))))) = true := rfl
  exact eq_of_eqB ((Foundations.allFin_sound (Foundations.allFin_sound (Foundations.allFin_sound H a) b) c) : eqB (mul (mul a b) c) (mul a (mul b c)) = true)

theorem one_mul' : ∀ a : F5, mul (mk 1) a = a := fun a => by
  have H : Foundations.allFin 5 (fun a => eqB (mul (mk 1) a) (a)) = true := rfl
  exact eq_of_eqB ((Foundations.allFin_sound H a) : eqB (mul (mk 1) a) (a) = true)

theorem add_mul' : ∀ a b c : F5, mul (add a b) c = add (mul a c) (mul b c) := fun a b c => by
  have H : Foundations.allFin 5 (fun a => Foundations.allFin 5 (fun b => Foundations.allFin 5 (fun c => eqB (mul (add a b) c) (add (mul a c) (mul b c))))) = true := rfl
  exact eq_of_eqB ((Foundations.allFin_sound (Foundations.allFin_sound (Foundations.allFin_sound H a) b) c) : eqB (mul (add a b) c) (add (mul a c) (mul b c)) = true)

theorem isZ_true' : ∀ a : F5, isZ a = true → a = mk 0 := fun _ h =>
  Fin.eq_of_val_eq (Nat.eq_of_beq_eq_true h)

theorem mul_inv' : ∀ a : F5, isZ a = false → mul a (inv a) = mk 1 := fun a h => by
  have H : Foundations.allFin 5 (fun a => (isZ a || eqB (mul a (inv a)) (mk 1))) = true := rfl
  have e : (isZ a || eqB (mul a (inv a)) (mk 1)) = true := Foundations.allFin_sound H a
  rw [h] at e
  exact eq_of_eqB e

theorem one_ne_zero' : mk 1 ≠ mk 0 := fun e =>
  Bool.noConfusion (congrArg isZ e : false = true)

end F5

instance instF5 : Field' F5 where
  add := F5.add
  mul := F5.mul
  neg := F5.neg
  sub := fun a b => F5.add a (F5.neg b)
  zero := F5.mk 0
  one := F5.mk 1
  inv := F5.inv
  isZ := F5.isZ
  add_comm := F5.add_comm'
  add_assoc := F5.add_assoc'
  zero_add := F5.zero_add'
  neg_add := F5.neg_add'
  sub_eq := fun _ _ => rfl
  mul_comm := F5.mul_comm'
  mul_assoc := F5.mul_assoc'
  one_mul := F5.one_mul'
  add_mul := F5.add_mul'
  isZ_true := F5.isZ_true'
  mul_inv := F5.mul_inv'
  one_ne_zero := F5.one_ne_zero'

/-- The field `ℤ/7`, carried by `Fin 7` (arithmetic modulo 7). -/
def F7 : Type := Fin 7

namespace F7

def val (a : F7) : Nat := Fin.val (n := 7) a
def mk (v : Nat) : F7 := ⟨v % 7, Nat.mod_lt _ (Nat.succ_pos 6)⟩
def add (a b : F7) : F7 := mk (val a + val b)
def mul (a b : F7) : F7 := mk (val a * val b)
def neg (a : F7) : F7 := mk (7 - val a)
/-- `a⁻¹ = a^5` for `a ≠ 0` (Fermat). -/
def inv (a : F7) : F7 := mk (val a * val a * val a * val a * val a)
def isZ (a : F7) : Bool := Nat.beq (val a) 0
def eqB (a b : F7) : Bool := Nat.beq (val a) (val b)

theorem eq_of_eqB {a b : F7} (h : eqB a b = true) : a = b :=
  Fin.eq_of_val_eq (Nat.eq_of_beq_eq_true h)
theorem add_comm' : ∀ a b : F7, add a b = add b a := fun a b => by
  have H : Foundations.allFin 7 (fun a => Foundations.allFin 7 (fun b => eqB (add a b) (add b a))) = true := rfl
  exact eq_of_eqB ((Foundations.allFin_sound (Foundations.allFin_sound H a) b) : eqB (add a b) (add b a) = true)

theorem add_assoc' : ∀ a b c : F7, add (add a b) c = add a (add b c) := fun a b c => by
  have H : Foundations.allFin 7 (fun a => Foundations.allFin 7 (fun b => Foundations.allFin 7 (fun c => eqB (add (add a b) c) (add a (add b c))))) = true := rfl
  exact eq_of_eqB ((Foundations.allFin_sound (Foundations.allFin_sound (Foundations.allFin_sound H a) b) c) : eqB (add (add a b) c) (add a (add b c)) = true)

theorem zero_add' : ∀ a : F7, add (mk 0) a = a := fun a => by
  have H : Foundations.allFin 7 (fun a => eqB (add (mk 0) a) (a)) = true := rfl
  exact eq_of_eqB ((Foundations.allFin_sound H a) : eqB (add (mk 0) a) (a) = true)

theorem neg_add' : ∀ a : F7, add (neg a) a = mk 0 := fun a => by
  have H : Foundations.allFin 7 (fun a => eqB (add (neg a) a) (mk 0)) = true := rfl
  exact eq_of_eqB ((Foundations.allFin_sound H a) : eqB (add (neg a) a) (mk 0) = true)

theorem mul_comm' : ∀ a b : F7, mul a b = mul b a := fun a b => by
  have H : Foundations.allFin 7 (fun a => Foundations.allFin 7 (fun b => eqB (mul a b) (mul b a))) = true := rfl
  exact eq_of_eqB ((Foundations.allFin_sound (Foundations.allFin_sound H a) b) : eqB (mul a b) (mul b a) = true)

theorem mul_assoc' : ∀ a b c : F7, mul (mul a b) c = mul a (mul b c) := fun a b c => by
  have H : Foundations.allFin 7 (fun a => Foundations.allFin 7 (fun b => Foundations.allFin 7 (fun c => eqB (mul (mul a b) c) (mul a (mul b c))))) = true := rfl
  exact eq_of_eqB ((Foundations.allFin_sound (Foundations.allFin_sound (Foundations.allFin_sound H a) b) c) : eqB (mul (mul a b) c) (mul a (mul b c)) = true)

theorem one_mul' : ∀ a : F7, mul (mk 1) a = a := fun a => by
  have H : Foundations.allFin 7 (fun a => eqB (mul (mk 1) a) (a)) = true := rfl
  exact eq_of_eqB ((Foundations.allFin_sound H a) : eqB (mul (mk 1) a) (a) = true)

theorem add_mul' : ∀ a b c : F7, mul (add a b) c = add (mul a c) (mul b c) := fun a b c => by
  have H : Foundations.allFin 7 (fun a => Foundations.allFin 7 (fun b => Foundations.allFin 7 (fun c => eqB (mul (add a b) c) (add (mul a c) (mul b c))))) = true := rfl
  exact eq_of_eqB ((Foundations.allFin_sound (Foundations.allFin_sound (Foundations.allFin_sound H a) b) c) : eqB (mul (add a b) c) (add (mul a c) (mul b c)) = true)

theorem isZ_true' : ∀ a : F7, isZ a = true → a = mk 0 := fun _ h =>
  Fin.eq_of_val_eq (Nat.eq_of_beq_eq_true h)

theorem mul_inv' : ∀ a : F7, isZ a = false → mul a (inv a) = mk 1 := fun a h => by
  have H : Foundations.allFin 7 (fun a => (isZ a || eqB (mul a (inv a)) (mk 1))) = true := rfl
  have e : (isZ a || eqB (mul a (inv a)) (mk 1)) = true := Foundations.allFin_sound H a
  rw [h] at e
  exact eq_of_eqB e

theorem one_ne_zero' : mk 1 ≠ mk 0 := fun e =>
  Bool.noConfusion (congrArg isZ e : false = true)

end F7

instance instF7 : Field' F7 where
  add := F7.add
  mul := F7.mul
  neg := F7.neg
  sub := fun a b => F7.add a (F7.neg b)
  zero := F7.mk 0
  one := F7.mk 1
  inv := F7.inv
  isZ := F7.isZ
  add_comm := F7.add_comm'
  add_assoc := F7.add_assoc'
  zero_add := F7.zero_add'
  neg_add := F7.neg_add'
  sub_eq := fun _ _ => rfl
  mul_comm := F7.mul_comm'
  mul_assoc := F7.mul_assoc'
  one_mul := F7.one_mul'
  add_mul := F7.add_mul'
  isZ_true := F7.isZ_true'
  mul_inv := F7.mul_inv'
  one_ne_zero := F7.one_ne_zero'

/-! ## 2. Proof plumbing (not needed to read the statements)

The internal development states its theorems for its own copy of the same definitions
(`Js2.Field'`, `Js2.fsum`, `J4k.mulJK`, …). This section proves that the public
definitions agree with the internal ones, and transports ranks along field isomorphisms
(used for the concrete fields). -/

section bridge
variable {K : Type}

/-- A public field structure, viewed as the internal one (same operations). -/
@[instance_reducible] def toJs2 (P : Field' K) : Js2.Field' K where
  toAdd := P.toAdd
  toMul := P.toMul
  toNeg := P.toNeg
  toSub := P.toSub
  zero := P.zero
  one := P.one
  inv := P.inv
  isZ := P.isZ
  add_comm := P.add_comm
  add_assoc := P.add_assoc
  zero_add := P.zero_add
  neg_add := P.neg_add
  sub_eq := P.sub_eq
  mul_comm := P.mul_comm
  mul_assoc := P.mul_assoc
  one_mul := P.one_mul
  add_mul := P.add_mul
  isZ_true := P.isZ_true
  mul_inv := P.mul_inv
  one_ne_zero := P.one_ne_zero

/-- An internal field structure, viewed as a public one (same operations). -/
@[instance_reducible] def ofJs2 (I : Js2.Field' K) : Field' K where
  toAdd := I.toAdd
  toMul := I.toMul
  toNeg := I.toNeg
  toSub := I.toSub
  zero := I.zero
  one := I.one
  inv := I.inv
  isZ := I.isZ
  add_comm := I.add_comm
  add_assoc := I.add_assoc
  zero_add := I.zero_add
  neg_add := I.neg_add
  sub_eq := I.sub_eq
  mul_comm := I.mul_comm
  mul_assoc := I.mul_assoc
  one_mul := I.one_mul
  add_mul := I.add_mul
  isZ_true := I.isZ_true
  mul_inv := I.mul_inv
  one_ne_zero := I.one_ne_zero

theorem fsum_congr [P : Field' K] : ∀ {n : Nat} {f g : Fin n → K}, (∀ i, f i = g i) → fsum f = fsum g
  | 0, _, _, _ => rfl
  | n+1, f, g, h => by
    show f ⟨0, Nat.succ_pos n⟩ + fsum (fun i => f i.succ) = g ⟨0, Nat.succ_pos n⟩ + fsum (fun i => g i.succ)
    rw [h ⟨0, Nat.succ_pos n⟩, fsum_congr (fun i => h i.succ)]

theorem fsumJ_congr {I : Js2.Field' K} : ∀ {n : Nat} {f g : Fin n → K}, (∀ i, f i = g i) →
    Js2.fsum f = Js2.fsum g
  | 0, _, _, _ => rfl
  | n+1, f, g, h => by
    show f ⟨0, Nat.succ_pos n⟩ + Js2.fsum (fun i => f i.succ) = g ⟨0, Nat.succ_pos n⟩ + Js2.fsum (fun i => g i.succ)
    rw [h ⟨0, Nat.succ_pos n⟩, fsumJ_congr (fun i => h i.succ)]

theorem fsum_js2 [P : Field' K] : ∀ {n : Nat} (f : Fin n → K), fsum f = @Js2.fsum K (toJs2 P) n f
  | 0, _ => rfl
  | n+1, f => congrArg (fun z => f ⟨0, Nat.succ_pos n⟩ + z) (fsum_js2 (fun i => f i.succ))

theorem dot_js2 [P : Field' K] {n : Nat} (u x : Fin n → K) : dot u x = @Js2.dot K (toJs2 P) n u x :=
  fsum_js2 _

theorem dot_congr [P : Field' K] {n : Nat} {u u' x x' : Fin n → K} (hu : ∀ i, u i = u' i)
    (hx : ∀ i, x i = x' i) : dot u x = dot u' x' :=
  fsum_congr (fun i => by rw [hu i, hx i])

theorem mulJK_js2 [P : Field' K] (s k : Nat) (x y : Fin (s+k) → K) (l : Fin (s+k)) :
    mulJK K s k x y l = @J4k.mulJK K (toJs2 P) s k x y l :=
  (fsum_js2 _).trans (fsumJ_congr (fun _ => (fsum_js2 _).trans (fsumJ_congr (fun _ => rfl))))

theorem mulJ_js2 [P : Field' K] (s : Nat) (x y : Fin (s+2) → K) (k : Fin (s+2)) :
    mulJ K s x y k = @Js2.mulJ K (toJs2 P) s x y k :=
  (fsum_js2 _).trans (fsumJ_congr (fun _ => (fsum_js2 _).trans (fsumJ_congr (fun _ => rfl))))

theorem decomp_js2 [P : Field' K] {n r : Nat} (u v w : Fin r → Fin n → K) (x y : Fin n → K) (k : Fin n) :
    fsum (fun t => dot (u t) x * dot (v t) y * w t k) =
      @Js2.fsum K (toJs2 P) r (fun t => @Js2.dot K (toJs2 P) n (u t) x * @Js2.dot K (toJs2 P) n (v t) y * w t k) :=
  (fsum_js2 _).trans (fsumJ_congr (fun t =>
    (congrArg (fun z => z * dot (v t) y * w t k) (dot_js2 (u t) x)).trans
      (congrArg (fun z => @Js2.dot K (toJs2 P) n (u t) x * z * w t k) (dot_js2 (v t) y))))

theorem rank_js2 [P : Field' K] {n : Nat} (μ μ' : (Fin n → K) → (Fin n → K) → Fin n → K)
    (hμ : ∀ x y k, μ x y k = μ' x y k) (r : Nat) :
    BilinRankLE μ r ↔ @Js2.BilinRankLE K (toJs2 P) n μ' r :=
  ⟨fun ⟨u, v, w, h⟩ => ⟨u, v, w, fun x y k => (hμ x y k).symm.trans ((h x y k).trans (decomp_js2 u v w x y k))⟩,
   fun ⟨u, v, w, h⟩ => ⟨u, v, w, fun x y k => (hμ x y k).trans ((h x y k).trans (decomp_js2 u v w x y k).symm)⟩⟩

theorem exact_js2 [P : Field' K] {n : Nat} (μ μ' : (Fin n → K) → (Fin n → K) → Fin n → K)
    (hμ : ∀ x y k, μ x y k = μ' x y k) (r : Nat) :
    ExactBilinRank μ r ↔ @Js2.ExactBilinRank K (toJs2 P) n μ' r :=
  ⟨fun ⟨h1, h2⟩ => ⟨(rank_js2 μ μ' hμ r).1 h1, fun r' h => h2 r' ((rank_js2 μ μ' hμ r').2 h)⟩,
   fun ⟨h1, h2⟩ => ⟨(rank_js2 μ μ' hμ r).2 h1, fun r' h => h2 r' ((rank_js2 μ μ' hμ r').1 h)⟩⟩

theorem rankJK_js2 [P : Field' K] (s k r : Nat) :
    BilinRankLE (mulJK K s k) r ↔ @Js2.BilinRankLE K (toJs2 P) (s+k) (@J4k.mulJK K (toJs2 P) s k) r :=
  rank_js2 _ _ (mulJK_js2 s k) r

theorem exactJK_js2 [P : Field' K] (s k r : Nat) :
    ExactBilinRank (mulJK K s k) r ↔ @Js2.ExactBilinRank K (toJs2 P) (s+k) (@J4k.mulJK K (toJs2 P) s k) r :=
  exact_js2 _ _ (mulJK_js2 s k) r

theorem rankJ_js2 [P : Field' K] (s r : Nat) :
    BilinRankLE (mulJ K s) r ↔ @Js2.BilinRankLE K (toJs2 P) (s+2) (@Js2.mulJ K (toJs2 P) s) r :=
  rank_js2 _ _ (mulJ_js2 s) r

theorem exactJ_js2 [P : Field' K] (s r : Nat) :
    ExactBilinRank (mulJ K s) r ↔ @Js2.ExactBilinRank K (toJs2 P) (s+2) (@Js2.mulJ K (toJs2 P) s) r :=
  exact_js2 _ _ (mulJ_js2 s) r

theorem mulJK_congr [P : Field' K] {s k : Nat} {x x' y y' : Fin (s+k) → K} (hx : ∀ i, x i = x' i)
    (hy : ∀ j, y j = y' j) (l : Fin (s+k)) : mulJK K s k x y l = mulJK K s k x' y' l :=
  fsum_congr (fun i => fsum_congr (fun j => by rw [hx i, hy j]))

end bridge

/-! ### Transport along field isomorphisms -/

/-- Multiplication given by a `0/1` structure-constant table `c` (common shape of `mulJ`, `mulJK`). -/
def mulT {K : Type} [Field' K] {n : Nat} (c : Nat → Nat → Nat → Bool) (x y : Fin n → K) (l : Fin n) : K :=
  fsum (fun i => fsum (fun j => x i * y j * (if c i.val j.val l.val = true then 1 else 0)))

/-- A field isomorphism (data and laws). -/
structure FieldIso (K L : Type) [Field' K] [Field' L] where
  to : K → L
  inv : L → K
  to_zero : to 0 = 0
  to_one : to 1 = 1
  to_add : ∀ a b, to (a + b) = to a + to b
  to_mul : ∀ a b, to (a * b) = to a * to b
  inv_zero : inv 0 = 0
  inv_one : inv 1 = 1
  inv_add : ∀ a b, inv (a + b) = inv a + inv b
  inv_mul : ∀ a b, inv (a * b) = inv a * inv b
  to_inv : ∀ b, to (inv b) = b
  inv_to : ∀ a, inv (to a) = a

section transport
variable {K L : Type} [Field' K] [Field' L]

def FieldIso.symm (e : FieldIso K L) : FieldIso L K :=
  ⟨e.inv, e.to, e.inv_zero, e.inv_one, e.inv_add, e.inv_mul, e.to_zero, e.to_one, e.to_add, e.to_mul,
   e.inv_to, e.to_inv⟩

theorem hom_fsum (φ : K → L) (h0 : φ 0 = 0) (ha : ∀ a b, φ (a + b) = φ a + φ b) :
    ∀ {n : Nat} (f : Fin n → K), φ (fsum f) = fsum (fun i => φ (f i))
  | 0, _ => h0
  | n+1, f => (ha _ _).trans (congrArg (fun z => φ (f ⟨0, Nat.succ_pos n⟩) + z) (hom_fsum φ h0 ha (fun i => f i.succ)))

theorem hom_dot (φ : K → L) (h0 : φ 0 = 0) (ha : ∀ a b, φ (a + b) = φ a + φ b)
    (hm : ∀ a b, φ (a * b) = φ a * φ b) {n : Nat} (u x : Fin n → K) :
    φ (dot u x) = dot (fun i => φ (u i)) (fun i => φ (x i)) :=
  (hom_fsum φ h0 ha _).trans (fsum_congr (fun i => hm (u i) (x i)))

theorem hom_ind (φ : K → L) (h0 : φ 0 = 0) (h1 : φ 1 = 1) (b : Bool) :
    φ (if b = true then 1 else 0) = if b = true then 1 else 0 := by
  cases b
  · exact h0
  · exact h1

theorem hom_mulT (φ : K → L) (h0 : φ 0 = 0) (h1 : φ 1 = 1) (ha : ∀ a b, φ (a + b) = φ a + φ b)
    (hm : ∀ a b, φ (a * b) = φ a * φ b) {n : Nat} (c : Nat → Nat → Nat → Bool) (x y : Fin n → K) (l : Fin n) :
    φ (mulT c x y l) = mulT c (fun i => φ (x i)) (fun j => φ (y j)) l :=
  (hom_fsum φ h0 ha _).trans (fsum_congr (fun i => (hom_fsum φ h0 ha _).trans (fsum_congr (fun j => by
    rw [hm, hm, hom_ind φ h0 h1]))))

theorem mulT_congr {n : Nat} (c : Nat → Nat → Nat → Bool) {x x' y y' : Fin n → L} (hx : ∀ i, x i = x' i)
    (hy : ∀ j, y j = y' j) (l : Fin n) : mulT c x y l = mulT c x' y' l :=
  fsum_congr (fun i => fsum_congr (fun j => by rw [hx i, hy j]))

theorem rankT_map (e : FieldIso K L) {n : Nat} (c : Nat → Nat → Nat → Bool) (r : Nat) :
    BilinRankLE (fun x y l => @mulT K _ n c x y l) r → BilinRankLE (fun x y l => @mulT L _ n c x y l) r :=
  fun ⟨u, v, w, h⟩ => ⟨fun t i => e.to (u t i), fun t i => e.to (v t i), fun t i => e.to (w t i), fun x y l => by
    have h' : mulT c (fun i => e.inv (x i)) (fun j => e.inv (y j)) l =
        fsum (fun t => dot (u t) (fun i => e.inv (x i)) * dot (v t) (fun j => e.inv (y j)) * w t l) :=
      h (fun i => e.inv (x i)) (fun j => e.inv (y j)) l
    have h2 := congrArg e.to h'
    rw [hom_mulT e.to e.to_zero e.to_one e.to_add e.to_mul, hom_fsum e.to e.to_zero e.to_add] at h2
    show mulT c x y l = fsum (fun t => dot (fun i => e.to (u t i)) x * dot (fun i => e.to (v t i)) y * e.to (w t l))
    refine (mulT_congr c (fun i => (e.to_inv (x i)).symm) (fun j => (e.to_inv (y j)).symm) l).trans
      (h2.trans (fsum_congr (fun t => ?_)))
    rw [e.to_mul, e.to_mul, hom_dot e.to e.to_zero e.to_add e.to_mul, hom_dot e.to e.to_zero e.to_add e.to_mul,
      dot_congr (fun _ => rfl) (fun i => e.to_inv (x i)), dot_congr (fun _ => rfl) (fun j => e.to_inv (y j))]⟩

theorem rankT_iff (e : FieldIso K L) {n : Nat} (c : Nat → Nat → Nat → Bool) (r : Nat) :
    BilinRankLE (fun x y l => @mulT K _ n c x y l) r ↔ BilinRankLE (fun x y l => @mulT L _ n c x y l) r :=
  ⟨rankT_map e c r, rankT_map e.symm c r⟩

theorem exactT_iff (e : FieldIso K L) {n : Nat} (c : Nat → Nat → Nat → Bool) (r : Nat) :
    ExactBilinRank (fun x y l => @mulT K _ n c x y l) r ↔ ExactBilinRank (fun x y l => @mulT L _ n c x y l) r :=
  ⟨fun ⟨h1, h2⟩ => ⟨(rankT_iff e c r).1 h1, fun r' h => h2 r' ((rankT_iff e c r').2 h)⟩,
   fun ⟨h1, h2⟩ => ⟨(rankT_iff e c r).2 h1, fun r' h => h2 r' ((rankT_iff e c r').1 h)⟩⟩

end transport

theorem rankJK_iso {K L : Type} {PK : Field' K} {PL : Field' L} (e : FieldIso K L) (s k r : Nat) :
    BilinRankLE (mulJK K s k) r ↔ BilinRankLE (mulJK L s k) r := rankT_iff e (jcoefK s k) r

theorem exactJK_iso {K L : Type} {PK : Field' K} {PL : Field' L} (e : FieldIso K L) (s k r : Nat) :
    ExactBilinRank (mulJK K s k) r ↔ ExactBilinRank (mulJK L s k) r := exactT_iff e (jcoefK s k) r

theorem rankJ_iso {K L : Type} {PK : Field' K} {PL : Field' L} (e : FieldIso K L) (s r : Nat) :
    BilinRankLE (mulJ K s) r ↔ BilinRankLE (mulJ L s) r := rankT_iff e (jcoef s) r

theorem exactJ_iso {K L : Type} {PK : Field' K} {PL : Field' L} (e : FieldIso K L) (s r : Nat) :
    ExactBilinRank (mulJ K s) r ↔ ExactBilinRank (mulJ L s) r := exactT_iff e (jcoef s) r


/-! ### The concrete fields agree with the internal ones -/

def F2.ofInt : Js2.F2 → F2
  | .e0 => .e0
  | .e1 => .e1

def F2.toInt : F2 → Js2.F2
  | .e0 => .e0
  | .e1 => .e1

def isoF2 : @FieldIso Js2.F2 F2 (ofJs2 Js2.instField'F2) instF2 :=
  @FieldIso.mk Js2.F2 F2 (ofJs2 Js2.instField'F2) instF2 F2.ofInt F2.toInt rfl rfl
    (by intro a b; cases a <;> cases b <;> rfl) (by intro a b; cases a <;> cases b <;> rfl) rfl rfl
    (by intro a b; cases a <;> cases b <;> rfl) (by intro a b; cases a <;> cases b <;> rfl)
    (by intro a; cases a <;> rfl) (by intro a; cases a <;> rfl)

def F4.ofInt : Jsk.F4 → F4
  | .z => .z
  | .o => .o
  | .w => .w
  | .w1 => .w1

def F4.toInt : F4 → Jsk.F4
  | .z => .z
  | .o => .o
  | .w => .w
  | .w1 => .w1

def isoF4 : @FieldIso Jsk.F4 F4 (ofJs2 Jsk.instF4) instF4 :=
  @FieldIso.mk Jsk.F4 F4 (ofJs2 Jsk.instF4) instF4 F4.ofInt F4.toInt rfl rfl
    (by intro a b; cases a <;> cases b <;> rfl) (by intro a b; cases a <;> cases b <;> rfl) rfl rfl
    (by intro a b; cases a <;> cases b <;> rfl) (by intro a b; cases a <;> cases b <;> rfl)
    (by intro a; cases a <;> rfl) (by intro a; cases a <;> rfl)

def isoF5 : @FieldIso J4k.F5 F5 (ofJs2 J4k.instF5) instF5 :=
  @FieldIso.mk J4k.F5 F5 (ofJs2 J4k.instF5) instF5 (fun a => a) (fun a => a) rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-! ### Bridge for the placement lemma

The internal placement lemma is stated for any type with the internal ring/field classes.
We equip a public field with those classes (same operations) and convert each notion. -/

section lemma3bridge
variable {K : Type} [P : Field' K]

@[instance_reducible] def pubOps : Foundations.FieldOps K := ⟨Field'.inv, Field'.isZ⟩

theorem pub_natF_succ : ∀ n : Nat, (OfNat.ofNat (n+1) : K) = OfNat.ofNat n + 1
  | 0 => (Field'.zero_add _).symm
  | _+1 => rfl

theorem pubCRing : Foundations.CRing K where
  add_comm := Field'.add_comm
  add_assoc := Field'.add_assoc
  zero_add := Field'.zero_add
  neg_add := Field'.neg_add
  sub_eq := Field'.sub_eq
  mul_comm := Field'.mul_comm
  mul_assoc := Field'.mul_assoc
  one_mul := Field'.one_mul
  add_mul := Field'.add_mul
  nat_succ := pub_natF_succ

attribute [local instance] pubOps pubCRing

theorem pubFld : Foundations.Fld K where
  isZ_true := Field'.isZ_true
  mul_inv := Field'.mul_inv
  one_ne_zero := Field'.one_ne_zero

attribute [local instance] pubFld

theorem sum_pub : ∀ {n : Nat} (f : Fin n → K), fsum f = Foundations.sum f
  | 0, _ => rfl
  | n+1, f => congrArg (fun z => f ⟨0, Nat.succ_pos n⟩ + z) (sum_pub (fun i => f i.succ))

theorem dot_pub {n : Nat} (u x : Fin n → K) : dot u x = Foundations.dot u x := sum_pub _

theorem bil_pub {N : Nat} (T : Fin N → Fin N → Fin N → K) (x y : Fin N → K) (k : Fin N) :
    bilT T x y k = Foundations.bil T x y k :=
  (sum_pub _).trans (Foundations.sum_congr (fun _ => sum_pub _))

theorem bilF_congr {N : Nat} (T : Fin N → Fin N → Fin N → K) {x x' y y' : Fin N → K}
    (hx : ∀ i, x i = x' i) (hy : ∀ j, y j = y' j) (k : Fin N) :
    Foundations.bil T x y k = Foundations.bil T x' y' k :=
  Foundations.sum_congr (fun i => Foundations.sum_congr (fun j => by rw [hx i, hy j]))

theorem decomp_pub {n r : Nat} (u v w : Fin r → Fin n → K) (x y : Fin n → K) (k : Fin n) :
    fsum (fun t => dot (u t) x * dot (v t) y * w t k) =
      Foundations.sum (fun t => Foundations.dot (u t) x * Foundations.dot (v t) y * w t k) :=
  (sum_pub _).trans (Foundations.sum_congr (fun t => by rw [dot_pub, dot_pub]))

theorem calg_int {N d : Nat} {T : Fin N → Fin N → Fin N → K} {e θ : Fin N → K} {E : Fin N → Fin d → K}
    (h : CAlg T e θ E) : Js2.CAlg T e θ E where
  hA := fun x y z k =>
    (bilF_congr T (fun i => (bil_pub T x y i).symm) (fun _ => rfl) k).trans
      ((bil_pub T _ z k).symm.trans ((h.hA x y z k).trans ((bil_pub T x _ k).trans
        (bilF_congr T (fun _ => rfl) (fun j => bil_pub T y z j) k))))
  hC := fun x y k => (bil_pub T x y k).symm.trans ((h.hC x y k).trans (bil_pub T y x k))
  hU := ⟨fun x k => (bil_pub T e x k).symm.trans (h.hU.1 x k), fun x k => (bil_pub T x e k).symm.trans (h.hU.2 x k)⟩
  hθe := (dot_pub θ e).symm.trans h.hθe
  hθm := fun x y =>
    (Foundations.dot_congr (fun _ => rfl) (fun k => (bil_pub T x y k).symm)).trans
      ((dot_pub θ _).symm.trans ((h.hθm x y).trans (by rw [dot_pub, dot_pub])))
  hinv := fun x hx => by
    obtain ⟨x', hx'⟩ := h.hinv x (fun e0 => hx ((dot_pub θ x).symm.trans e0))
    exact ⟨x', fun k => (bil_pub T x' x k).symm.trans (hx' k)⟩
  hEθ := fun z => (Foundations.dot_congr (fun _ => rfl) (fun l => (dot_pub (E l) z).symm)).trans
    ((dot_pub θ _).symm.trans (h.hEθ z))
  hEi := fun z hz => h.hEi z (fun l => (dot_pub (E l) z).trans (hz l))
  hEs := fun x hx => by
    obtain ⟨z, hz⟩ := h.hEs x ((dot_pub θ x).trans hx)
    exact ⟨z, fun l => (hz l).trans (dot_pub (E l) z)⟩

theorem lemma3_pub {N d : Nat} {T : Fin N → Fin N → Fin N → K} {e θ : Fin N → K} {E : Fin N → Fin d → K}
    (hA : CAlg T e θ E) {r : Nat} (hdr : d + N = r) (hr : r + 1 ≤ N + N)
    (hmin : ¬ BilinRankLE (bilT T) r) {u v w : Fin (r+1) → Fin N → K} (hdec : Decomp (bilT T) u v w) :
    Plc T e := by
  have hmin' : ¬ Foundations.BilinRankLE (Foundations.bil T) r := fun ⟨u', v', w', hd⟩ =>
    hmin ⟨u', v', w', fun x y k => (bil_pub T x y k).trans ((hd x y k).trans (decomp_pub u' v' w' x y k).symm)⟩
  have hdec' : Foundations.Decomp (Foundations.bil T) u v w := fun x y k =>
    (bil_pub T x y k).symm.trans ((hdec x y k).trans (decomp_pub u v w x y k))
  obtain ⟨U, V, Z1, Z2, k0, l0, h1, h2, h3, h4, h5⟩ := Js2.lemma3 (calg_int hA) hdr hr hmin' hdec'
  exact ⟨U, V, Z1, Z2, k0, l0, h1, h2,
    fun φ hφ => h3 φ (fun k => (dot_pub φ (U k)).symm.trans (hφ k)),
    fun φ hφ => h4 φ (fun l => (dot_pub φ (V l)).symm.trans (hφ l)),
    fun k l => by
      obtain ⟨c, c', hc⟩ := h5 k l
      exact ⟨c, c', fun q => (bil_pub T (U k) (V l) q).trans (hc q)⟩⟩

end lemma3bridge

/-! ## 3. Main theorems

All statements below are about the definitions of Section 1. -/

/-! ### `J_{s,2}`: exact rank over every field -/

/-- Lower bound over every field (any characteristic, any size): `R(J_{s,2}) ≥ 2(s+2)` for `s ≥ 3`. -/
theorem j2_lower {K : Type} [P : Field' K] {s : Nat} (hs : 3 ≤ s) {r : Nat}
    (h : BilinRankLE (mulJ K s) r) : 2 * (s + 2) ≤ r :=
  @Js2.j2_lower K (toJs2 P) s hs r ((rankJ_js2 s r).1 h)

/-- Upper bound: if `K` has `2s - 5` distinct elements then `R(J_{s,2}) ≤ 2(s+2)`. -/
theorem j2_upper {K : Type} [P : Field' K] {s : Nat} (hs : 3 ≤ s) (q : Fin (2 * s - 5) → K)
    (hq : ∀ i j, q i = q j → i = j) : BilinRankLE (mulJ K s) (2 * (s + 2)) :=
  (rankJ_js2 s _).2 (@Js2.j2_upper K (toJs2 P) s hs q hq)

/-- Exact value `R(J_{s,2}) = 2(s+2)` when `K` has `2s - 5` distinct elements. -/
theorem j2_exact {K : Type} [P : Field' K] {s : Nat} (hs : 3 ≤ s) (q : Fin (2 * s - 5) → K)
    (hq : ∀ i j, q i = q j → i = j) : ExactBilinRank (mulJ K s) (2 * (s + 2)) :=
  (exactJ_js2 s _).2 (@Js2.j2_exact K (toJs2 P) s hs q hq)

/-- `R(J_{3,2}) = 10` over every field. -/
theorem j2_exact_s3 {K : Type} [P : Field' K] : ExactBilinRank (mulJ K 3) 10 :=
  (exactJ_js2 3 10).2 (@Js2.j2_exact_s3 K (toJs2 P))

/-- `R_{F_2}(J_{4,2}) ≤ 13` (explicit 13-term decomposition). -/
theorem j42_upper13 : BilinRankLE (mulJ F2 4) 13 :=
  (rankJ_iso isoF2 4 13).1 ((rankJ_js2 (P := ofJs2 Js2.instField'F2) 4 13).2 Js2.j42_upper13)

/-- Over `F_2` there is no 12-term decomposition of `J_{4,2}`. -/
theorem j42_no12 : ¬ BilinRankLE (mulJ F2 4) 12 := fun h =>
  Js2.j42_no12 ((rankJ_js2 (P := ofJs2 Js2.instField'F2) 4 12).1 ((rankJ_iso isoF2 4 12).2 h))

/-- `R_{F_2}(J_{4,2}) ≥ 13`. -/
theorem j42_f2_lower : ∀ r, BilinRankLE (mulJ F2 4) r → 13 ≤ r := fun r h =>
  Js2.j42_f2_lower r ((rankJ_js2 (P := ofJs2 Js2.instField'F2) 4 r).1 ((rankJ_iso isoF2 4 r).2 h))

/-- `R_{F_2}(J_{4,2}) = 13 = 2(s+2) + 1`: the threshold `|K| ≥ 2s - 5` cannot be dropped. -/
theorem j42_f2_exact_13 : ExactBilinRank (mulJ F2 4) 13 :=
  (exactJ_iso isoF2 4 13).1 ((exactJ_js2 (P := ofJs2 Js2.instField'F2) 4 13).2 Js2.j42_f2_exact_13)

/-! ### Placement lemma (elementary commutative version of Lysikov's Lemma 3) -/

/-- Placement lemma: let `A = (K^N, bilT T)` be a commutative local algebra with maximal ideal of
dimension `d` (data `CAlg`), and let `r = d + N` with `r + 1 ≤ 2N`. If `A` has no `r`-term
decomposition but has an `(r+1)`-term decomposition, then `A` admits a placement `Plc T e`.
Note the hypothesis `d + N = r`. -/
theorem lemma3 {K : Type} [P : Field' K] {N d : Nat} {T : Fin N → Fin N → Fin N → K} {e θ : Fin N → K}
    {E : Fin N → Fin d → K} (hA : CAlg T e θ E) {r : Nat} (hdr : d + N = r) (hr : r + 1 ≤ N + N)
    (hmin : ¬ BilinRankLE (bilT T) r) {u v w : Fin (r+1) → Fin N → K} (hdec : Decomp (bilT T) u v w) :
    Plc T e :=
  lemma3_pub hA hdr hr hmin hdec

/-! ### `J_{4,3}` and `J_{4,4}` -/

/-- `R(J_{4,3}) ≥ 14` over every field. -/
theorem j43_lower_14 {K : Type} [P : Field' K] {r : Nat} (h : BilinRankLE (mulJK K 4 3) r) : 14 ≤ r :=
  @J4k.j43_lower_14 K (toJs2 P) r ((rankJK_js2 4 3 r).1 h)

/-- `R(J_{4,3}) ≤ 14` if `2 ≠ 0` in `K` and `K` has 5 distinct elements. -/
theorem j43_upper_char_ne2 {K : Type} [P : Field' K] (h2 : (2 : K) ≠ 0) (q : Fin 5 → K)
    (hq : ∀ i j, q i = q j → i = j) : BilinRankLE (mulJK K 4 3) 14 :=
  (rankJK_js2 4 3 14).2 (@J4k.j43_upper_char_ne2 K (toJs2 P) h2 q hq)

/-- `R(J_{4,3}) = 14` if `2 ≠ 0` in `K` and `K` has 5 distinct elements. -/
theorem j43_exact_14 {K : Type} [P : Field' K] (h2 : (2 : K) ≠ 0) (q : Fin 5 → K)
    (hq : ∀ i j, q i = q j → i = j) : ExactBilinRank (mulJK K 4 3) 14 :=
  ⟨j43_upper_char_ne2 h2 q hq, fun _ h => j43_lower_14 h⟩

/-- `R(J_{4,4}) ≥ 16` over every field. -/
theorem j44_lower_16 {K : Type} [P : Field' K] {r : Nat} (h : BilinRankLE (mulJK K 4 4) r) : 16 ≤ r :=
  @J4k.j44_lower_16 K (toJs2 P) r ((rankJK_js2 4 4 r).1 h)

/-- `R(J_{4,4}) ≤ 16` if `2 ≠ 0` in `K` and `K` has 7 distinct elements. -/
theorem j44_upper_char_ne2 {K : Type} [P : Field' K] (h2 : (2 : K) ≠ 0) (q : Fin 7 → K)
    (hq : ∀ i j, q i = q j → i = j) : BilinRankLE (mulJK K 4 4) 16 :=
  (rankJK_js2 4 4 16).2 (@J4k.j44_upper_char_ne2 K (toJs2 P) h2 q hq)

/-- `R(J_{4,4}) = 16` if `2 ≠ 0` in `K` and `K` has 7 distinct elements. -/
theorem j44_exact_16 {K : Type} [P : Field' K] (h2 : (2 : K) ≠ 0) (q : Fin 7 → K)
    (hq : ∀ i j, q i = q j → i = j) : ExactBilinRank (mulJK K 4 4) 16 :=
  ⟨j44_upper_char_ne2 h2 q hq, fun _ h => j44_lower_16 h⟩

/-- In characteristic 2 the element `a2 X² + a3 X³ + c0 ε + c1 εX + c2 εX²` of `J_{4,3}` squares to 0. -/
theorem j43_char2_sq_collapse {K : Type} [P : Field' K] (h2 : (2 : K) = 0) (a2 a3 c0 c1 c2 : K) :
    ∀ l, mulJK K 4 3 (w43 a2 a3 c0 c1 c2) (w43 a2 a3 c0 c1 c2) l = 0 := fun l =>
  (mulJK_js2 4 3 _ _ l).trans (@J4k.j43_char2_sq_collapse_field K (toJs2 P) h2 a2 a3 c0 c1 c2 l)

/-- In characteristic 2 the element `a2 X² + a3 X³ + c0 ε + c1 εX + c2 εX² + c3 εX³` of `J_{4,4}` squares to 0. -/
theorem j44_char2_sq_collapse {K : Type} [P : Field' K] (h2 : (2 : K) = 0) (a2 a3 c0 c1 c2 c3 : K) :
    ∀ l, mulJK K 4 4 (w44 a2 a3 c0 c1 c2 c3) (w44 a2 a3 c0 c1 c2 c3) l = 0 := fun l =>
  (mulJK_js2 4 4 _ _ l).trans (@J4k.j44_char2_sq_collapse_field K (toJs2 P) h2 a2 a3 c0 c1 c2 c3 l)

/-! ### Algebra laws of `J_{s,k}` -/

theorem mulJK_comm {K : Type} [P : Field' K] (s k : Nat) (x y : Fin (s+k) → K) (l : Fin (s+k)) :
    mulJK K s k x y l = mulJK K s k y x l :=
  (mulJK_js2 s k x y l).trans ((@Jsk.mulJK_comm K (toJs2 P) s k x y l).trans (mulJK_js2 s k y x l).symm)

/-- Associativity needs `k ≤ s` (for `k > s` the table is not associative). -/
theorem mulJK_assoc {K : Type} [P : Field' K] {s k : Nat} (hk : k ≤ s) (x y z : Fin (s+k) → K) (l : Fin (s+k)) :
    mulJK K s k (mulJK K s k x y) z l = mulJK K s k x (mulJK K s k y z) l :=
  (mulJK_congr (fun i => mulJK_js2 s k x y i) (fun _ => rfl) l).trans ((mulJK_js2 s k _ z l).trans
    ((@Jsk.mulJK_assoc K (toJs2 P) s k hk x y z l).trans ((mulJK_js2 s k x _ l).symm.trans
      (mulJK_congr (fun _ => rfl) (fun j => (mulJK_js2 s k y z j).symm) l))))

/-- `e_0 = 1` is a two-sided unit of `J_{s,k}` (`1 ≤ s`). -/
theorem mulJK_one {K : Type} [P : Field' K] {s k : Nat} (hs : 1 ≤ s) (x : Fin (s+k) → K) (l : Fin (s+k)) :
    mulJK K s k oneJ x l = x l ∧ mulJK K s k x oneJ l = x l :=
  ⟨(mulJK_js2 s k _ x l).trans (@Jsk.mulJK_one K (toJs2 P) s k hs x l).1,
   (mulJK_js2 s k x _ l).trans (@Jsk.mulJK_one K (toJs2 P) s k hs x l).2⟩

/-- `J_{s,2}` is the case `k = 2` of `J_{s,k}` (the two tables agree definitionally). -/
theorem mulJK_two {K : Type} [P : Field' K] (s : Nat) : mulJK K s 2 = mulJ K s := rfl

/-! ### Theorem M: peeling and monotonicity of the excess `R(J_{s,k}) - 2(s+k)` -/

/-- Peeling in the `s` direction (needs `k ≤ s` and `1 ≤ s`; see `peel_s_needs_pos`). -/
theorem j_peel_s {K : Type} [P : Field' K] {s k r : Nat} (hk : k ≤ s) (hs : 1 ≤ s)
    (h : BilinRankLE (mulJK K (s+1) k) r) : 2 ≤ r ∧ BilinRankLE (mulJK K s k) (r - 2) :=
  have h' := @Jsk.j_peel_s K (toJs2 P) s k r hk hs ((rankJK_js2 (s+1) k r).1 h)
  ⟨h'.1, (rankJK_js2 s k (r-2)).2 h'.2⟩

/-- Peeling in the `k` direction (needs `k + 1 ≤ s`). -/
theorem j_peel_k {K : Type} [P : Field' K] {s k r : Nat} (hs : k + 1 ≤ s)
    (h : BilinRankLE (mulJK K s (k+1)) r) : 2 ≤ r ∧ BilinRankLE (mulJK K s k) (r - 2) :=
  have h' := @Jsk.j_peel_k K (toJs2 P) s k r hs ((rankJK_js2 s (k+1) r).1 h)
  ⟨h'.1, (rankJK_js2 s k (r-2)).2 h'.2⟩

/-- Theorem M: for `1 ≤ k₀ ≤ s₀ ≤ s`, `k₀ ≤ k ≤ s`, a decomposition of `J_{s,k}` with `r` terms gives
one of `J_{s₀,k₀}` with `r - 2((s - s₀) + (k - k₀))` terms; so the excess `R - 2(s+k)` never decreases. -/
theorem j_excess_mono {K : Type} [P : Field' K] {s k s₀ k₀ r : Nat} (hs : s₀ ≤ s) (hk : k₀ ≤ k)
    (h0 : k₀ ≤ s₀) (h1 : k ≤ s) (hk0 : 1 ≤ k₀) (h : BilinRankLE (mulJK K s k) r) :
    2 * ((s - s₀) + (k - k₀)) ≤ r ∧
      BilinRankLE (mulJK K s₀ k₀) (r - 2 * ((s - s₀) + (k - k₀))) :=
  have h' := @Jsk.j_excess_mono K (toJs2 P) s k s₀ k₀ r hs hk h0 h1 hk0 ((rankJK_js2 s k r).1 h)
  ⟨h'.1, (rankJK_js2 s₀ k₀ _).2 h'.2⟩

/-- Every field: `R(J_{s,k}) ≥ 2(s+k)` for `2 ≤ k ≤ s` and `3 ≤ s` (sharp: see `j22_f5_exact_7`). -/
theorem jsk_lower_all_fields {K : Type} [P : Field' K] {s k r : Nat} (hk2 : 2 ≤ k) (hks : k ≤ s)
    (hs3 : 3 ≤ s) (h : BilinRankLE (mulJK K s k) r) : 2 * (s + k) ≤ r :=
  @Jsk.jsk_lower_all_fields K (toJs2 P) s k r hk2 hks hs3 ((rankJK_js2 s k r).1 h)

/-- Every field: `R(J_{s,k}) ≥ 2(s+k) - 1` for `1 ≤ k ≤ s` (Alder–Strassen shape). -/
theorem jsk_lower_as {K : Type} [P : Field' K] {s k r : Nat} (hk : 1 ≤ k) (hks : k ≤ s)
    (h : BilinRankLE (mulJK K s k) r) : 2 * (s + k) ≤ r + 1 :=
  @Jsk.jsk_lower_as K (toJs2 P) s k r hk hks ((rankJK_js2 s k r).1 h)

/-! ### Small fields -/

/-- `R_{F_5}(J_{2,2}) = 7 < 8 = 2n`: the condition `3 ≤ s` in `jsk_lower_all_fields` cannot be dropped. -/
theorem j22_f5_exact_7 : ExactBilinRank (mulJK F5 2 2) 7 :=
  (exactJK_iso isoF5 2 2 7).1 ((exactJK_js2 (P := ofJs2 J4k.instF5) 2 2 7).2 Jsk.j22_f5_exact_7)

/-- The bound `R ≥ 2(s+k)` fails for `(s,k) = (2,2)` over `F_5`. -/
theorem j22_ge8_fails_F5 : ¬ (∀ r, BilinRankLE (mulJK F5 2 2) r → 2 * (2 + 2) ≤ r) := fun h =>
  absurd (h 7 j22_f5_exact_7.1) (by decide)

/-- Over `F_2` there is no 12-term decomposition of `J_{3,3}`. -/
theorem f2_j33_no12 : ¬ BilinRankLE (mulJK F2 3 3) 12 := fun h =>
  Jsk.f2_j33_no12 ((rankJK_js2 (P := ofJs2 Js2.instField'F2) 3 3 12).1 ((rankJK_iso isoF2 3 3 12).2 h))

/-- `R_{F_2}(J_{3,3}) ≥ 13`. -/
theorem f2_j33_lower : ∀ r, BilinRankLE (mulJK F2 3 3) r → 13 ≤ r := fun r h =>
  Jsk.f2_j33_lower r ((rankJK_js2 (P := ofJs2 Js2.instField'F2) 3 3 r).1 ((rankJK_iso isoF2 3 3 r).2 h))

/-- Over `F_2`: `R(J_{s,k}) ≥ 2(s+k) + 1` whenever `2 ≤ k ≤ s` and `s + k ≥ 6`. -/
theorem f2_below_threshold_all {s k : Nat} (hk2 : 2 ≤ k) (hks : k ≤ s) (h6 : 6 ≤ s + k) :
    ∀ r, BilinRankLE (mulJK F2 s k) r → 2 * (s + k) + 1 ≤ r := fun r h =>
  Jsk.f2_below_threshold_all hk2 hks h6 r
    ((rankJK_js2 (P := ofJs2 Js2.instField'F2) s k r).1 ((rankJK_iso isoF2 s k r).2 h))

/-- `R_{F_4}(J_{3,3}) = 12 = 2n` (characteristic 2 does not by itself force `2n + 1`). -/
theorem f4_j33_exact_12 : ExactBilinRank (mulJK F4 3 3) 12 :=
  (exactJK_iso isoF4 3 3 12).1 ((exactJK_js2 (P := ofJs2 Jsk.instF4) 3 3 12).2 Jsk.f4_j33_exact_12)

/-- `j_peel_s` needs `1 ≤ s`: `J_{1,0} = F_2` has rank 1, so "`R ≥ 2`" fails at `s = k = 0`. -/
theorem peel_s_needs_pos : ¬ (∀ r, BilinRankLE (mulJK F2 (0 + 1) 0) r → 2 ≤ r) := fun h =>
  Jsk.peel_s_needs_pos (fun r h' =>
    h r ((rankJK_iso isoF2 (0 + 1) 0 r).1 ((rankJK_js2 (P := ofJs2 Js2.instField'F2) (0 + 1) 0 r).2 h')))

/-! ### The hypotheses of `j43_exact_14` and `j44_exact_16` are satisfiable -/

theorem two_ne_zero_F5 : (2 : F5) ≠ 0 := fun e => Bool.noConfusion (congrArg F5.isZ e : false = true)

theorem two_ne_zero_F7 : (2 : F7) ≠ 0 := fun e => Bool.noConfusion (congrArg F7.isZ e : false = true)

/-- `R_{F_5}(J_{4,3}) = 14`. -/
theorem j43_exact_F5 : ExactBilinRank (mulJK F5 4 3) 14 :=
  j43_exact_14 two_ne_zero_F5 (fun i => i) (fun _ _ h => h)

/-- `R_{F_7}(J_{4,4}) = 16`. -/
theorem j44_exact_F7 : ExactBilinRank (mulJK F7 4 4) 16 :=
  j44_exact_16 two_ne_zero_F7 (fun i => i) (fun _ _ h => h)

end LocalAlgebraRank
