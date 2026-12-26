import LocalAlgebraRank.Foundations.Arith
import LocalAlgebraRank.Foundations.Local

/-!
# `LocalAlgebraRank.MatrixKit.Idx`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.MatrixKit
open LocalAlgebraRank.Foundations

theorem pos_of_lt_mul : ∀ {a b k : Nat}, k < a * b → 0 < a
  | 0, b, k, h => by
    rw [Nat.zero_mul] at h
    exact absurd h (Nat.not_lt_zero k)
  | a+1, _, _, _ => Nat.succ_pos a

theorem pr_lt {a b : Nat} (i : Fin a) (j : Fin b) : i.val + a * j.val < a * b := by
  have h2 : a * (j.val + 1) ≤ a * b := Nat.mul_le_mul_left a j.isLt
  have h1 : i.val < a := i.isLt
  lin [i.val, a, j.val, b] using h1, h2

def pr {a b : Nat} (i : Fin a) (j : Fin b) : Fin (a * b) := ⟨i.val + a * j.val, pr_lt i j⟩

theorem div_lt_of_lt_mul {a b k : Nat} (h : k < a * b) : k / a < b := by
  have ha : 0 < a := pos_of_lt_mul h
  obtain ⟨r, _, e⟩ := div_spec k a ha
  cases Nat.lt_or_ge (k / a) b with
  | inl h1 => exact h1
  | inr h1 =>
    exfalso
    have h2 : a * b ≤ a * (k / a) := Nat.mul_le_mul_left a h1
    have e' : a * (k / a) + r = k := e.symm
    lin [k, a, b, k / a, r] using h, h2, e'

def p1 {a b : Nat} (k : Fin (a * b)) : Fin a := ⟨k.val % a, Nat.mod_lt k.val (pos_of_lt_mul k.isLt)⟩

def p2 {a b : Nat} (k : Fin (a * b)) : Fin b := ⟨k.val / a, div_lt_of_lt_mul k.isLt⟩

theorem p1_pr {a b : Nat} (i : Fin a) (j : Fin b) : p1 (pr i j) = i :=
  Fin.ext (mod_unique i.isLt (Nat.add_comm i.val (a * j.val)))

theorem p2_pr {a b : Nat} (i : Fin a) (j : Fin b) : p2 (pr i j) = j := by
  apply Fin.ext
  show (i.val + a * j.val) / a = j.val
  have ha : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  obtain ⟨r, hr, e⟩ := div_spec (i.val + a * j.val) a ha
  have e2 : a * ((i.val + a * j.val) / a) + r = a * j.val + i.val := by
    rw [← e]; exact Nat.add_comm _ _
  exact quot_unique hr i.isLt e2

theorem pr_p {a b : Nat} (k : Fin (a * b)) : pr (p1 k) (p2 k) = k := by
  apply Fin.ext
  show k.val % a + a * (k.val / a) = k.val
  have ha : 0 < a := pos_of_lt_mul k.isLt
  obtain ⟨q, e⟩ := mod_spec k.val a ha
  obtain ⟨r, hr, e'⟩ := div_spec k.val a ha
  have h1 : a * q + k.val % a = a * (k.val / a) + r := e.symm.trans e'
  have h2 : q = k.val / a := quot_unique (Nat.mod_lt k.val ha) hr h1
  rw [← h2, Nat.add_comm]
  exact e.symm

theorem pr_inj {a b : Nat} {i i' : Fin a} {j j' : Fin b} (h : pr i j = pr i' j') : i = i' ∧ j = j' := by
  have h1 := congrArg p1 h
  have h2 := congrArg p2 h
  rw [p1_pr, p1_pr] at h1
  rw [p2_pr, p2_pr] at h2
  exact ⟨h1, h2⟩

section
variable {R : Type} [Add R] [Mul R] [Neg R] [Sub R] [∀ n, OfNat R n] [CRing R]

theorem sum_split (p : Nat) : ∀ (q : Nat) (f : Fin (p + q) → R),
    ∑ k, f k = (∑ i, f ⟨(i : Fin q).val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_left q p)⟩)
      + ∑ k, f ⟨(k : Fin p).val + q, Nat.add_lt_add_right k.isLt q⟩
  | 0, f => by
    show ∑ k, f k = 0 + ∑ k, f k
    rw [CRing.zero_add]
  | q+1, f => by
    have ih := sum_split p q (fun k => f k.succ)
    exact (congrArg (fun z => f fz + z) ih).trans (CRing.add_assoc _ _ _).symm

theorem sum_pair (a : Nat) : ∀ (b : Nat) (h : Fin (a * b) → R), ∑ k, h k = ∑ j, ∑ i, h (pr i j)
  | 0, _ => rfl
  | b+1, h => by
    have e1 := sum_split (a * b) a h
    have ih := sum_pair a b (fun k => h ⟨k.val + a, Nat.add_lt_add_right k.isLt a⟩)
    rw [sum_succ (fun j => ∑ i, h (pr i j))]
    refine e1.trans ?_
    have e2 : (∑ i, h ⟨(i : Fin a).val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_left a (a * b))⟩)
        = ∑ i, h (pr i (fz : Fin (b+1))) := sum_congr (fun i => congrArg h (Fin.ext rfl))
    have e3 : (∑ k, h ⟨(k : Fin (a * b)).val + a, Nat.add_lt_add_right k.isLt a⟩)
        = ∑ j, ∑ i, h (pr i (Fin.succ j)) := by
      rw [ih]
      exact sum_congr (fun j => sum_congr (fun i => congrArg h (Fin.ext (Nat.add_assoc _ _ _))))
    rw [e2, e3]

theorem sum_pair' (a b : Nat) (h : Fin (a * b) → R) : ∑ k, h k = ∑ i, ∑ j, h (pr i j) := by
  rw [sum_pair a b h]
  exact sum_comm (fun j i => h (pr i j))

end

end LocalAlgebraRank.MatrixKit
