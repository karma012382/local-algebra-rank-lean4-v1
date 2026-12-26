import LocalAlgebraRank.Js2.J32
import LocalAlgebraRank.Js2.Peel
import LocalAlgebraRank.Js2.Bridge

/-!
# `LocalAlgebraRank.Js2.Lower`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.Js2
open LocalAlgebraRank.Foundations

variable {K : Type} [Field' K]

theorem two_le_add_three (m : Nat) : 2 ≤ m + 3 :=
  Nat.le_trans (Nat.le_succ 2) (Nat.le_add_left 3 m)

theorem j2_lower_bil : ∀ (s : Nat), 3 ≤ s → ∀ {r : Nat},
    LocalAlgebraRank.Foundations.BilinRankLE (bil (jT K s)) r → 2 * (s + 2) ≤ r
  | 0, h, _, _ => absurd h (by decide)
  | 1, h, _, _ => absurd h (by decide)
  | 2, h, _, _ => absurd h (by decide)
  | 3, _, _, hr => j32_lower hr
  | m+4, _, _, hr => by
      obtain ⟨r', h1, h2⟩ := j2_step (s := m+3) (two_le_add_three m) hr
      have ih : 2 * (m + 3 + 2) ≤ r' :=
        j2_lower_bil (m+3) (Nat.le_add_left 3 m) h1
      exact Nat.le_trans (Nat.add_le_add_right ih 2) h2

theorem j2_lower {s : Nat} (hs : 3 ≤ s) {r : Nat} (hr : BilinRankLE (mulJ K s) r) :
    2 * (s + 2) ≤ r :=
  j2_lower_bil s hs ((rankJ_iff s r).1 hr)

end LocalAlgebraRank.Js2
