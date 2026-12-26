import LocalAlgebraRank.MatrixKit.Idx

/-!
# `LocalAlgebraRank.MatrixKit.Mat`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.MatrixKit
open LocalAlgebraRank.Foundations

section
variable {F : Type}

def unfl {n : Nat} (x : Fin (n * n) → F) : Fin n → Fin n → F := fun i j => x (pr i j)

def flat {n : Nat} (X : Fin n → Fin n → F) : Fin (n * n) → F := fun k => X (p1 k) (p2 k)

theorem unfl_flat {n : Nat} (X : Fin n → Fin n → F) (i j : Fin n) : unfl (flat X) i j = X i j := by
  show X (p1 (pr i j)) (p2 (pr i j)) = X i j
  rw [p1_pr, p2_pr]

theorem flat_unfl {n : Nat} (x : Fin (n * n) → F) (k : Fin (n * n)) : flat (unfl x) k = x k :=
  congrArg x (pr_p k)

theorem flat_pr {n : Nat} (X : Fin n → Fin n → F) (i j : Fin n) : flat X (pr i j) = X i j :=
  unfl_flat X i j

end

section
variable {F : Type} [Add F] [Mul F] [∀ n, OfNat F n]

def matMul {n : Nat} (X Y : Fin n → Fin n → F) : Fin n → Fin n → F := fun i j => ∑ s, X i s * Y s j

def mmF (n : Nat) (x y : Fin (n * n) → F) : Fin (n * n) → F := flat (matMul (unfl x) (unfl y))

def mu {n : Nat} (a b : Fin n) : Fin n → Fin n → F :=
  fun i j => if i = a then (if j = b then 1 else 0) else 0

theorem matMul_congr {n : Nat} {X X' Y Y' : Fin n → Fin n → F} (hX : ∀ i j, X i j = X' i j)
    (hY : ∀ i j, Y i j = Y' i j) (i j : Fin n) : matMul X Y i j = matMul X' Y' i j :=
  sum_congr (fun s => by rw [hX, hY])

theorem decomp_mat {n r : Nat} {u v w : Fin r → Fin (n * n) → F} (hd : Decomp (mmF n) u v w)
    (X Y : Fin n → Fin n → F) (i j : Fin n) :
    matMul X Y i j = ∑ t, dot (u t) (flat X) * dot (v t) (flat Y) * w t (pr i j) := by
  have h := hd (flat X) (flat Y) (pr i j)
  have e : mmF n (flat X) (flat Y) (pr i j) = matMul X Y i j := by
    show matMul (unfl (flat X)) (unfl (flat Y)) (p1 (pr i j)) (p2 (pr i j)) = matMul X Y i j
    rw [p1_pr, p2_pr]
    exact matMul_congr (unfl_flat X) (unfl_flat Y) i j
  exact e.symm.trans h

end

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [CRing F]

theorem sum_delta_r {n : Nat} (c : Fin n → F) (k : Fin n) :
    ∑ l, c l * (if k = l then 1 else 0) = c k := by
  refine (sum_congr (fun l => ?_)).trans (sum_ite_eq' k c)
  by_cases e : k = l
  · rw [ite_eq_left e, ite_eq_left e, rmul_one]
  · rw [ite_eq_right e, ite_eq_right e, rmul_zero]

theorem matMul_mu_right {n : Nat} (X : Fin n → Fin n → F) (a b i j : Fin n) :
    matMul X (mu a b) i j = if j = b then X i a else 0 := by
  refine (sum_single a _ (fun s hs => ?_)).trans ?_
  · show X i s * (if s = a then (if j = b then 1 else 0) else 0) = 0
    rw [ite_eq_right hs, rmul_zero]
  · show X i a * (if a = a then (if j = b then 1 else 0) else 0) = if j = b then X i a else 0
    rw [ite_eq_left rfl]
    by_cases hj : j = b
    · rw [ite_eq_left hj, ite_eq_left hj, rmul_one]
    · rw [ite_eq_right hj, ite_eq_right hj, rmul_zero]

theorem matMul_mu_left {n : Nat} (Y : Fin n → Fin n → F) (a b i j : Fin n) :
    matMul (mu a b) Y i j = if i = a then Y b j else 0 := by
  by_cases hi : i = a
  · rw [ite_eq_left hi]
    have e : ∀ s, mu a b i s * Y s j = ev b s * Y s j := fun s => by
      show (if i = a then (if s = b then 1 else 0) else 0) * Y s j = _
      rw [ite_eq_left hi]; rfl
    exact (sum_congr e).trans (dot_ev_left (fun s => Y s j) b)
  · rw [ite_eq_right hi]
    refine sum_eq_zero (fun s => ?_)
    show (if i = a then (if s = b then 1 else 0) else 0) * Y s j = 0
    rw [ite_eq_right hi, rzero_mul]

theorem matMul_sub_left {n : Nat} (X X' Y : Fin n → Fin n → F) (i j : Fin n) :
    matMul (fun a b => X a b - X' a b) Y i j = matMul X Y i j - matMul X' Y i j := by
  show ∑ s, (X i s - X' i s) * Y s j = (∑ s, X i s * Y s j) - ∑ s, X' i s * Y s j
  rw [← sum_sub]
  exact sum_congr (fun s => by ring)

theorem matMul_sub_right {n : Nat} (X Y Y' : Fin n → Fin n → F) (i j : Fin n) :
    matMul X (fun a b => Y a b - Y' a b) i j = matMul X Y i j - matMul X Y' i j := by
  show ∑ s, X i s * (Y s j - Y' s j) = (∑ s, X i s * Y s j) - ∑ s, X i s * Y' s j
  rw [← sum_sub]
  exact sum_congr (fun s => by ring)

theorem row_fun {n : Nat} (p : Fin n → F) (X Y : Fin n → Fin n → F) (j : Fin n) :
    ∑ i, p i * matMul X Y i j = ∑ s, (∑ i, p i * X i s) * Y s j := by
  have h1 : ∀ i, p i * matMul X Y i j = ∑ s, p i * X i s * Y s j := fun i => by
    show p i * ∑ s, X i s * Y s j = _
    rw [← sum_mul_left]
    exact sum_congr (fun s => (CRing.mul_assoc _ _ _).symm)
  rw [sum_congr h1, sum_comm]
  exact sum_congr (fun s => sum_mul_right _ _)

theorem col_fun {n r : Nat} (γ : Fin r → F) (ω : Fin r → Fin n → F) (x : Fin n → F) :
    ∑ i, (∑ t, γ t * ω t i) * x i = ∑ t, γ t * dot (ω t) x := by
  have h1 : ∀ i, (∑ t, γ t * ω t i) * x i = ∑ t, γ t * (ω t i * x i) := fun i => by
    rw [← sum_mul_right]
    exact sum_congr (fun t => CRing.mul_assoc _ _ _)
  rw [sum_congr h1, sum_comm]
  exact sum_congr (fun t => sum_mul_left _ _)

theorem dot_flat_sub {n : Nat} (u : Fin (n * n) → F) (X X' : Fin n → Fin n → F) :
    dot u (flat (fun a b => X a b - X' a b)) = dot u (flat X) - dot u (flat X') :=
  dot_sub_right u (flat X) (flat X')

def piR {n : Nat} (p : Fin n → F) (j : Fin n) : Fin (n * n) → F :=
  fun k => if p2 k = j then p (p1 k) else 0

theorem piR_dot {n : Nat} (p : Fin n → F) (j : Fin n) (x : Fin (n * n) → F) :
    dot (piR p j) x = ∑ i, p i * x (pr i j) := by
  have e := sum_pair' n n (fun k => (if p2 k = j then p (p1 k) else 0) * x k)
  refine e.trans (sum_congr (fun i => ?_))
  refine (sum_single j _ (fun j' hj' => ?_)).trans ?_
  · show (if p2 (pr i j') = j then p (p1 (pr i j')) else 0) * x (pr i j') = 0
    rw [p2_pr, ite_eq_right hj', rzero_mul]
  · show (if p2 (pr i j) = j then p (p1 (pr i j)) else 0) * x (pr i j) = p i * x (pr i j)
    rw [p2_pr, p1_pr, ite_eq_left rfl]

end

end LocalAlgebraRank.MatrixKit
