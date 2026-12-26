import LocalAlgebraRank.Js2.Upper
import LocalAlgebraRank.Js2.Lower

/-!
# `LocalAlgebraRank.Js2.Exact`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.Js2

variable {K : Type} [Field' K]

theorem j2_exact {s : Nat} (hs : 3 ≤ s) (q : Fin (2*s-5) → K) (hq : ∀ i j, q i = q j → i = j) :
    ExactBilinRank (mulJ K s) (2*(s+2)) :=
  ⟨j2_upper hs q hq, fun _ h => j2_lower hs h⟩

theorem j2_exact_s3 : ExactBilinRank (mulJ K 3) 10 :=
  ⟨j2_upper_s3, fun _ h => j2_lower (Nat.le_refl 3) h⟩

end LocalAlgebraRank.Js2
