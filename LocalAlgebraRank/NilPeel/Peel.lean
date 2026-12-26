import LocalAlgebraRank.NilPeel.Alg

/-!
# `LocalAlgebraRank.NilPeel.Peel`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.NilPeel
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [FieldOps F] [Fld F]

theorem peel_nil {N d m r : Nat} (hN : N = m + d) {T : Fin N → Fin N → Fin N → F}
    {T' : Fin m → Fin m → Fin m → F} {e : Fin N → F} (hA : Assoc T) (he : UnitE T e)
    (P : Fin m → Fin N → F) (hP : MulHom T T' P) (hS : Onto P) (hnil : NilKer T e P)
    (hr : BilinRankLE (bil T) r) : ∃ s, BilinRankLE (bil T') s ∧ s + 2 * d ≤ r := by

  obtain ⟨s1, E1, hs1, hPE1, hg1⟩ := descent hN hr P hS
    (fun x _ hx l => by rw [← he.2 x l]; exact hx e l)

  have hnd2 : ∀ y : Fin N → F, (∀ i, mv P y i = 0) →
      (∀ (z : Fin m → F) k, bil T (mv E1 z) y k = 0) → ∀ l, y l = 0 := by
    intro y _ hy
    have hPi1 : ∀ i, mv P (fun l => e l - mv E1 (mv P e) l) i = 0 := fun i => by
      show dot (P i) (fun l => e l - mv E1 (mv P e) l) = 0
      rw [dot_sub_right]
      have h1 : dot (P i) (mv E1 (mv P e)) = dot (P i) e := hPE1 (mv P e) i
      rw [h1, rsub_self]
    have hi1y : ∀ k, bil T (fun l => e l - mv E1 (mv P e) l) y k = y k := fun k => by
      rw [bil_sub_left, he.1 y k, hy (mv P e) k, CRing.sub_eq, rneg_zero, radd_zero]
    have hpow : ∀ j k, bil T (pw T e (fun l => e l - mv E1 (mv P e) l) j) y k = y k := by
      intro j
      induction j with
      | zero => exact fun k => he.1 y k
      | succ j ih =>
        intro k
        show bil T (bil T (fun l => e l - mv E1 (mv P e) l) (pw T e (fun l => e l - mv E1 (mv P e) l) j)) y k = y k
        rw [hA]
        exact (bil_ext T (fun l => rfl) ih k).trans (hi1y k)
    obtain ⟨K, hK⟩ := hnil _ hPi1
    intro l
    rw [← hpow K l]
    exact bil_zero_left T hK y l

  obtain ⟨s2, E2, hs2, hPE2, hg2⟩ := descent hN (rank_flip hg1) P hS hnd2

  refine ⟨s2, rank_congr (fun z z' i => ?_) (rank_out P (rank_flip hg2)), ?_⟩
  · show mv P (bil T (mv E1 z) (mv E2 z')) i = bil T' z z' i
    rw [hP]
    exact bil_ext T' (fun j => hPE1 z j) (fun j => hPE2 z' j) i
  · have h2 : 2 * d = d + d := Nat.two_mul d
    rw [h2, ← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right hs2 d) hs1

end

end LocalAlgebraRank.NilPeel
