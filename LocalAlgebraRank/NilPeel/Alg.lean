import LocalAlgebraRank.NilPeel.Kit

/-!
# `LocalAlgebraRank.NilPeel.Alg`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.NilPeel
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [CRing F]

def Assoc {n : Nat} (T : Fin n → Fin n → Fin n → F) : Prop :=
  ∀ x y z k, bil T (bil T x y) z k = bil T x (bil T y z) k

def UnitE {n : Nat} (T : Fin n → Fin n → Fin n → F) (e : Fin n → F) : Prop :=
  (∀ x k, bil T e x k = x k) ∧ (∀ x k, bil T x e k = x k)

def MulHom {N m : Nat} (T : Fin N → Fin N → Fin N → F) (T' : Fin m → Fin m → Fin m → F)
    (P : Fin m → Fin N → F) : Prop :=
  ∀ x y i, mv P (bil T x y) i = bil T' (mv P x) (mv P y) i

def Onto {N m : Nat} (P : Fin m → Fin N → F) : Prop :=
  ∀ z : Fin m → F, ∃ x, ∀ i, mv P x i = z i

def pw {n : Nat} (T : Fin n → Fin n → Fin n → F) (e x : Fin n → F) : Nat → Fin n → F
  | 0 => e
  | k+1 => bil T x (pw T e x k)

def NilKer {N m : Nat} (T : Fin N → Fin N → Fin N → F) (e : Fin N → F) (P : Fin m → Fin N → F) : Prop :=
  ∀ x, (∀ i, mv P x i = 0) → ∃ k, ∀ l, pw T e x k l = 0

theorem bil_sub_left {n m p : Nat} (T : Fin n → Fin m → Fin p → F) (x x' : Fin n → F) (y : Fin m → F)
    (k : Fin p) : bil T (fun i => x i - x' i) y k = bil T x y k - bil T x' y k := by
  show ∑ i, ∑ j, (x i - x' i) * y j * T i j k
    = (∑ i, ∑ j, x i * y j * T i j k) - ∑ i, ∑ j, x' i * y j * T i j k
  rw [← sum_sub]
  refine sum_congr (fun i => ?_)
  rw [← sum_sub]
  exact sum_congr (fun j => by ring)

theorem bil_sub_right {n m p : Nat} (T : Fin n → Fin m → Fin p → F) (x : Fin n → F) (y y' : Fin m → F)
    (k : Fin p) : bil T x (fun j => y j - y' j) k = bil T x y k - bil T x y' k := by
  show ∑ i, ∑ j, x i * (y j - y' j) * T i j k
    = (∑ i, ∑ j, x i * y j * T i j k) - ∑ i, ∑ j, x i * y' j * T i j k
  rw [← sum_sub]
  refine sum_congr (fun i => ?_)
  rw [← sum_sub]
  exact sum_congr (fun j => by ring)

theorem bil_add_left {n m p : Nat} (T : Fin n → Fin m → Fin p → F) (x x' : Fin n → F) (y : Fin m → F)
    (k : Fin p) : bil T (fun i => x i + x' i) y k = bil T x y k + bil T x' y k := by
  show ∑ i, ∑ j, (x i + x' i) * y j * T i j k
    = (∑ i, ∑ j, x i * y j * T i j k) + ∑ i, ∑ j, x' i * y j * T i j k
  rw [← sum_add]
  refine sum_congr (fun i => ?_)
  rw [← sum_add]
  exact sum_congr (fun j => by ring)

theorem bil_add_right {n m p : Nat} (T : Fin n → Fin m → Fin p → F) (x : Fin n → F) (y y' : Fin m → F)
    (k : Fin p) : bil T x (fun j => y j + y' j) k = bil T x y k + bil T x y' k := by
  show ∑ i, ∑ j, x i * (y j + y' j) * T i j k
    = (∑ i, ∑ j, x i * y j * T i j k) + ∑ i, ∑ j, x i * y' j * T i j k
  rw [← sum_add]
  refine sum_congr (fun i => ?_)
  rw [← sum_add]
  exact sum_congr (fun j => by ring)

theorem bil_zero_left {n m p : Nat} (T : Fin n → Fin m → Fin p → F) {x : Fin n → F} (hx : ∀ i, x i = 0)
    (y : Fin m → F) (k : Fin p) : bil T x y k = 0 :=
  sum_eq_zero (fun i => sum_eq_zero (fun j => by rw [hx i, rzero_mul, rzero_mul]))

theorem bil_zero_right {n m p : Nat} (T : Fin n → Fin m → Fin p → F) (x : Fin n → F) {y : Fin m → F}
    (hy : ∀ j, y j = 0) (k : Fin p) : bil T x y k = 0 :=
  sum_eq_zero (fun i => sum_eq_zero (fun j => by rw [hy j, rmul_zero, rzero_mul]))

theorem mv_decomp {N p r : Nat} {T : Fin N → Fin N → Fin N → F} {u v w : Fin r → Fin N → F}
    (hd : Decomp (bil T) u v w) (Q : Fin p → Fin N → F) (x y : Fin N → F) (i : Fin p) :
    mv Q (bil T x y) i = ∑ t, dot (u t) x * dot (v t) y * mv Q (w t) i := by
  show dot (Q i) (bil T x y) = _
  rw [dot_congr (fun _ => rfl) (fun q => hd x y q), dot_lin]
  rfl

end

end LocalAlgebraRank.NilPeel
