import LocalAlgebraRank.Jsk.Mono

/-!
# `LocalAlgebraRank.Jsk.AS`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.Jsk
open LocalAlgebraRank.Foundations LocalAlgebraRank.NilPeel LocalAlgebraRank.Js2 LocalAlgebraRank.J4k

section
variable {K : Type} [Field' K]

theorem j10_pos : ¬ LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K 1 0)) 0 := by
  intro ⟨u, v, w, hd⟩
  have h0 : 0 < 1 + 0 := Nat.zero_lt_succ 0
  have hu : UnitE (jTK K 1 0) (ev ⟨0, h0⟩) := tv_unit (Nat.le_refl 1) rfl h0
  have e1 : bil (jTK K 1 0) (ev ⟨0, h0⟩) (ev ⟨0, h0⟩) ⟨0, h0⟩ = (1 : K) :=
    (hu.1 _ _).trans (ite_eq_left rfl)
  have e2 := hd (ev ⟨0, h0⟩) (ev ⟨0, h0⟩) ⟨0, h0⟩
  rw [e1] at e2
  exact Fld.one_ne_zero e2

theorem j11_lower_bil {r : Nat} (h : LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K 1 1)) r) : 3 ≤ r := by
  obtain ⟨r1, h1, h2⟩ := peel_k_bil (K := K) (s := 1) (k := 0) (Nat.le_refl 1) h
  cases Nat.eq_or_lt_of_le (Nat.zero_le r1) with
  | inl e =>
    rw [← e] at h1
    exact absurd h1 j10_pos
  | inr hlt => exact Nat.le_trans (Nat.add_le_add_right hlt 2) h2

theorem arith_as (ds dk r1 r : Nat) (h1 : 3 ≤ r1) (h2 : r1 + 2 * (ds + dk) ≤ r) :
    2 * (1 + ds + (1 + dk)) ≤ r + 1 := by
  rw [Nat.add_add_add_comm 1 ds 1 dk, Nat.mul_add]
  have h3 : 3 + 2 * (ds + dk) ≤ r := Nat.le_trans (Nat.add_le_add_right h1 _) h2
  exact Nat.le_trans (Nat.le_of_eq (Nat.add_right_comm 3 (2 * (ds + dk)) 1).symm) (Nat.succ_le_succ h3)

theorem jsk_lower_as {s k r : Nat} (hk₁ : 1 ≤ k) (hks : k ≤ s)
    (h : LocalAlgebraRank.Js2.BilinRankLE (mulJK K s k) r) : 2 * (s + k) ≤ r + 1 := by
  have hb := (rankK_iff s k r).1 h
  obtain ⟨dk, rfl⟩ := Nat.le.dest hk₁
  obtain ⟨ds, rfl⟩ := Nat.le.dest (Nat.le_trans hk₁ hks)
  obtain ⟨r1, h1, h2⟩ := excess_ex (K := K) (s₀ := 1) (k₀ := 1) (Nat.le_refl 1) hks (Nat.le_refl 1) hb
  exact arith_as ds dk r1 r (j11_lower_bil h1) h2

end

end LocalAlgebraRank.Jsk
