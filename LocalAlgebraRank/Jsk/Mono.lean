import LocalAlgebraRank.Jsk.Peel

/-!
# `LocalAlgebraRank.Jsk.Mono`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.Jsk
open LocalAlgebraRank.Foundations LocalAlgebraRank.NilPeel LocalAlgebraRank.Js2 LocalAlgebraRank.J4k

theorem arith_step {a b c d : Nat} (h1 : a + 2 * b ≤ c) (h2 : c + 2 ≤ d) : a + 2 * (b + 1) ≤ d :=
  Nat.le_trans (by rw [Nat.mul_succ, ← Nat.add_assoc]; exact Nat.add_le_add_right h1 2) h2

theorem arith_two {a b c d e : Nat} (h1 : a + 2 * b ≤ c) (h2 : c + 2 * d ≤ e) : a + 2 * (b + d) ≤ e :=
  Nat.le_trans (by rw [Nat.mul_add, ← Nat.add_assoc]; exact Nat.add_le_add_right h1 (2 * d)) h2

section
variable {K : Type} [Field' K]

theorem chain_k {s k₀ : Nat} : ∀ (d : Nat), k₀ + d ≤ s → ∀ {r : Nat},
    LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K s (k₀ + d))) r →
    ∃ r', LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K s k₀)) r' ∧ r' + 2 * d ≤ r
  | 0, _, r, h => ⟨r, h, Nat.le_refl r⟩
  | d+1, hd, _, h => by
    obtain ⟨r1, h1, h2⟩ := peel_k_bil (K := K) (s := s) (k := k₀ + d) hd h
    obtain ⟨r2, h3, h4⟩ := chain_k d (Nat.le_trans (Nat.le_succ _) hd) h1
    exact ⟨r2, h3, arith_step h4 h2⟩

theorem chain_s {s₀ k₀ : Nat} (h0 : k₀ ≤ s₀) (h1 : 1 ≤ s₀) : ∀ (d : Nat) {r : Nat},
    LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K (s₀ + d) k₀)) r →
    ∃ r', LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K s₀ k₀)) r' ∧ r' + 2 * d ≤ r
  | 0, r, h => ⟨r, h, Nat.le_refl r⟩
  | d+1, _, h => by
    obtain ⟨r1, h1', h2⟩ := peel_s_bil (K := K) (s := s₀ + d) (k := k₀)
      (Nat.le_trans h0 (nle_add_r s₀ d)) (Nat.le_trans h1 (nle_add_r s₀ d)) h
    obtain ⟨r2, h3, h4⟩ := chain_s h0 h1 d h1'
    exact ⟨r2, h3, arith_step h4 h2⟩

theorem excess_ex {s₀ k₀ ds dk : Nat} (h0 : k₀ ≤ s₀) (h1 : k₀ + dk ≤ s₀ + ds) (hk0 : 1 ≤ k₀) {r : Nat}
    (h : LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K (s₀ + ds) (k₀ + dk))) r) :
    ∃ r', LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K s₀ k₀)) r' ∧ r' + 2 * (ds + dk) ≤ r := by
  obtain ⟨r1, h2, h3⟩ := chain_k dk h1 h
  obtain ⟨r2, h4, h5⟩ := chain_s h0 (Nat.le_trans hk0 h0) ds h2
  exact ⟨r2, h4, arith_two h5 h3⟩

theorem j_excess_mono {s k s₀ k₀ r : Nat} (hs : s₀ ≤ s) (hk : k₀ ≤ k) (h0 : k₀ ≤ s₀) (h1 : k ≤ s)
    (hk0 : 1 ≤ k₀) (h : LocalAlgebraRank.Js2.BilinRankLE (mulJK K s k) r) :
    2 * ((s - s₀) + (k - k₀)) ≤ r ∧
    LocalAlgebraRank.Js2.BilinRankLE (mulJK K s₀ k₀) (r - 2 * ((s - s₀) + (k - k₀))) := by
  obtain ⟨ds, rfl⟩ := Nat.le.dest hs
  obtain ⟨dk, rfl⟩ := Nat.le.dest hk
  rw [nadd_sub_cancel_left, nadd_sub_cancel_left]
  obtain ⟨r', h2, h3⟩ := excess_ex h0 h1 hk0 ((rankK_iff (s₀ + ds) (k₀ + dk) r).1 h)
  exact ⟨le_of_add_le_right' h3, (rankK_iff s₀ k₀ _).2 (rank_mono h2 (le_sub_of_add_le' h3))⟩

theorem arith_low (ds dk : Nat) : 2 * (3 + ds + (2 + dk)) = 2 * (3 + 2) + 2 * (ds + dk) := by
  rw [Nat.add_add_add_comm 3 ds 2 dk, Nat.mul_add]

theorem jsk_lower_bil {s k : Nat} (hk2 : 2 ≤ k) (hks : k ≤ s) (hs3 : 3 ≤ s) {r : Nat}
    (h : LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K s k)) r) : 2 * (s + k) ≤ r := by
  obtain ⟨ds, rfl⟩ := Nat.le.dest hs3
  obtain ⟨dk, rfl⟩ := Nat.le.dest hk2
  obtain ⟨r', h2, h3⟩ := excess_ex (s₀ := 3) (k₀ := 2) (Nat.le_succ 2) hks (Nat.le_succ 1) h
  have h4 : 2 * (3 + 2) ≤ r' := j2_lower_bil 3 (Nat.le_refl 3) h2
  rw [arith_low]
  exact Nat.le_trans (Nat.add_le_add_right h4 _) h3

theorem jsk_lower_all_fields {s k r : Nat} (hk2 : 2 ≤ k) (hks : k ≤ s) (hs3 : 3 ≤ s)
    (h : LocalAlgebraRank.Js2.BilinRankLE (mulJK K s k) r) : 2 * (s + k) ≤ r :=
  jsk_lower_bil hk2 hks hs3 ((rankK_iff s k r).1 h)

end

end LocalAlgebraRank.Jsk
