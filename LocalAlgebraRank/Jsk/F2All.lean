import LocalAlgebraRank.Jsk.F2J33

/-!
# `LocalAlgebraRank.Jsk.F2All`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.Jsk
open LocalAlgebraRank.Foundations LocalAlgebraRank.NilPeel LocalAlgebraRank.Js2 LocalAlgebraRank.J4k

theorem arith_f2 (a b ds dk : Nat) :
    2 * (a + ds + (b + dk)) + 1 = 2 * (a + b) + 1 + 2 * (ds + dk) := by
  rw [Nat.add_add_add_comm a ds b dk, Nat.mul_add, Nat.add_right_comm (2 * (a + b)) (2 * (ds + dk)) 1]

theorem le_of_succ_succ {a b : Nat} (h : a + 2 ≤ b + 2) : a ≤ b :=
  Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)

theorem f2_row2_bil {ds : Nat} {r : Nat} (h : LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK LocalAlgebraRank.Js2.F2 (4 + ds) (2 + 0))) r) :
    2 * ((4 + ds) + (2 + 0)) + 1 ≤ r := by
  obtain ⟨r', h2, h3⟩ := excess_ex (K := LocalAlgebraRank.Js2.F2) (s₀ := 4) (k₀ := 2) (ds := ds) (dk := 0)
    (Nat.le_succ_of_le (Nat.le_succ 2)) (Nat.le_trans (Nat.le_succ_of_le (Nat.le_succ 2)) (nle_add_r 4 ds))
    (Nat.le_succ 1) h
  have h13 : 13 ≤ r' := j42_f2_lower r' ((rankJ_iff 4 r').2 h2)
  rw [arith_f2]
  exact Nat.le_trans (Nat.add_le_add_right h13 _) h3

theorem f2_k3_bil {ds dk : Nat} (hks : 3 + dk ≤ 3 + ds) {r : Nat}
    (h : LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK LocalAlgebraRank.Js2.F2 (3 + ds) (3 + dk))) r) :
    2 * ((3 + ds) + (3 + dk)) + 1 ≤ r := by
  obtain ⟨r', h2, h3⟩ := excess_ex (K := LocalAlgebraRank.Js2.F2) (s₀ := 3) (k₀ := 3) (Nat.le_refl 3) hks
    (Nat.le_succ_of_le (Nat.le_succ 1)) h
  have h13 : 13 ≤ r' := f2_j33_lower_bil h2
  rw [arith_f2]
  exact Nat.le_trans (Nat.add_le_add_right h13 _) h3

theorem f2_below_threshold_all {s k : Nat} (hk2 : 2 ≤ k) (hks : k ≤ s) (h6 : 6 ≤ s + k) :
    ∀ r, LocalAlgebraRank.Js2.BilinRankLE (mulJK LocalAlgebraRank.Js2.F2 s k) r → 2 * (s + k) + 1 ≤ r := by
  intro r h
  have hb := (rankK_iff s k r).1 h
  cases Nat.lt_or_ge k 3 with
  | inl hlt =>
    have e : k = 2 := Nat.le_antisymm (Nat.le_of_lt_succ hlt) hk2
    subst e
    have hs4 : 4 ≤ s := le_of_succ_succ h6
    obtain ⟨ds, rfl⟩ := Nat.le.dest hs4
    exact f2_row2_bil hb
  | inr hge =>
    obtain ⟨dk, rfl⟩ := Nat.le.dest hge
    obtain ⟨ds, rfl⟩ := Nat.le.dest (Nat.le_trans hge hks)
    exact f2_k3_bil hks hb

end LocalAlgebraRank.Jsk
