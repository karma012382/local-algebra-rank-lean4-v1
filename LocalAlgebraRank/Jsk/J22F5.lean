import LocalAlgebraRank.J4k.Fp
import LocalAlgebraRank.Jsk.AS
import LocalAlgebraRank.Js2.F2J42

/-!
# `LocalAlgebraRank.Jsk.J22F5`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.Jsk
open LocalAlgebraRank.Foundations LocalAlgebraRank.Js2 LocalAlgebraRank.J4k

def dec5 (c : Nat) : Fin 4 → F5 := fun i => ZP.mk' 4 (Nat.mod (Nat.div c (Nat.pow 5 i.val)) 5)

def w7u : List Nat := [1, 375, 466, 436, 281, 66, 65]
def w7v : List Nat := [1, 375, 466, 436, 281, 66, 65]
def w7w : List Nat := [456, 435, 155, 215, 120, 105, 420]

def j22U (t : Fin 7) : Fin 4 → F5 := dec5 (nth w7u t.val)
def j22V (t : Fin 7) : Fin 4 → F5 := dec5 (nth w7v t.val)
def j22W (t : Fin 7) : Fin 4 → F5 := dec5 (nth w7w t.val)

theorem j22_w7_check : tcheck (jTK F5 2 2) j22U j22V j22W = true := by decide +kernel

theorem j22_f5_rank7 : LocalAlgebraRank.Js2.BilinRankLE (mulJK F5 2 2) 7 :=
  (rankK_iff 2 2 7).2 ⟨j22U, j22V, j22W, decomp_of_check (fun _ _ _ => rfl) j22_w7_check⟩

theorem j22_ge8_fails_F5 : ¬ (∀ r, LocalAlgebraRank.Js2.BilinRankLE (mulJK F5 2 2) r → 2 * (2 + 2) ≤ r) :=
  fun h => absurd (h 7 j22_f5_rank7) (by decide)

theorem j22_f5_exact_7 : LocalAlgebraRank.Js2.ExactBilinRank (mulJK F5 2 2) 7 :=
  ⟨j22_f5_rank7, fun _ h => Nat.le_of_succ_le_succ (jsk_lower_as (Nat.le_succ 1) (Nat.le_refl 2) h)⟩

def e0F2 (_ : Fin 1) : Fin 1 → LocalAlgebraRank.Js2.F2 := fun _ => LocalAlgebraRank.Js2.F2.e1

theorem j10_check : tcheck (jTK LocalAlgebraRank.Js2.F2 1 0) e0F2 e0F2 e0F2 = true := by decide +kernel

theorem j10_rank_one : LocalAlgebraRank.Js2.BilinRankLE (mulJK LocalAlgebraRank.Js2.F2 (0 + 1) 0) 1 :=
  (rankK_iff 1 0 1).2 ⟨e0F2, e0F2, e0F2, decomp_of_check (fun _ _ _ => rfl) j10_check⟩

theorem peel_s_needs_pos : ¬ (∀ r, LocalAlgebraRank.Js2.BilinRankLE (mulJK LocalAlgebraRank.Js2.F2 (0 + 1) 0) r → 2 ≤ r) :=
  fun h => absurd (h 1 j10_rank_one) (by decide)

end LocalAlgebraRank.Jsk
