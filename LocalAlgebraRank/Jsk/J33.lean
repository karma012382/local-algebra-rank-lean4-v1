import LocalAlgebraRank.Js2.J42
import LocalAlgebraRank.Jsk.Alg

/-!
# `LocalAlgebraRank.Jsk.J33`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.Jsk
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit LocalAlgebraRank.NilPeel LocalAlgebraRank.TightPlusOne LocalAlgebraRank.Js2 LocalAlgebraRank.J4k

section
variable {K : Type} [Field' K]

theorem m33_0 (x y : Fin 6 → K) : bil (jTK K 3 3) x y j0 = x j0 * y j0 := by
  show ∑ i, ∑ j, x i * y j * jTK K 3 3 i j j0 = _
  rw [sum6, sum6, sum6, sum6, sum6, sum6, sum6]
  show (((((((((((x j0 * y j0 * 1) + x j0 * y j1 * 0) + x j0 * y j2 * 0) + x j0 * y j3 * 0) + x j0 * y j4 * 0) + x j0 * y j5 * 0)) + ((((((x j1 * y j0 * 0) + x j1 * y j1 * 0) + x j1 * y j2 * 0) + x j1 * y j3 * 0) + x j1 * y j4 * 0) + x j1 * y j5 * 0)) + ((((((x j2 * y j0 * 0) + x j2 * y j1 * 0) + x j2 * y j2 * 0) + x j2 * y j3 * 0) + x j2 * y j4 * 0) + x j2 * y j5 * 0)) + ((((((x j3 * y j0 * 0) + x j3 * y j1 * 0) + x j3 * y j2 * 0) + x j3 * y j3 * 0) + x j3 * y j4 * 0) + x j3 * y j5 * 0)) + ((((((x j4 * y j0 * 0) + x j4 * y j1 * 0) + x j4 * y j2 * 0) + x j4 * y j3 * 0) + x j4 * y j4 * 0) + x j4 * y j5 * 0)) + ((((((x j5 * y j0 * 0) + x j5 * y j1 * 0) + x j5 * y j2 * 0) + x j5 * y j3 * 0) + x j5 * y j4 * 0) + x j5 * y j5 * 0) = _
  repeat rw [rmul_zero]
  repeat rw [radd_zero]
  repeat rw [CRing.zero_add]
  repeat rw [rmul_one]

theorem m33_1 (x y : Fin 6 → K) : bil (jTK K 3 3) x y j1 = x j0 * y j1 + x j1 * y j0 := by
  show ∑ i, ∑ j, x i * y j * jTK K 3 3 i j j1 = _
  rw [sum6, sum6, sum6, sum6, sum6, sum6, sum6]
  show (((((((((((x j0 * y j0 * 0) + x j0 * y j1 * 1) + x j0 * y j2 * 0) + x j0 * y j3 * 0) + x j0 * y j4 * 0) + x j0 * y j5 * 0)) + ((((((x j1 * y j0 * 1) + x j1 * y j1 * 0) + x j1 * y j2 * 0) + x j1 * y j3 * 0) + x j1 * y j4 * 0) + x j1 * y j5 * 0)) + ((((((x j2 * y j0 * 0) + x j2 * y j1 * 0) + x j2 * y j2 * 0) + x j2 * y j3 * 0) + x j2 * y j4 * 0) + x j2 * y j5 * 0)) + ((((((x j3 * y j0 * 0) + x j3 * y j1 * 0) + x j3 * y j2 * 0) + x j3 * y j3 * 0) + x j3 * y j4 * 0) + x j3 * y j5 * 0)) + ((((((x j4 * y j0 * 0) + x j4 * y j1 * 0) + x j4 * y j2 * 0) + x j4 * y j3 * 0) + x j4 * y j4 * 0) + x j4 * y j5 * 0)) + ((((((x j5 * y j0 * 0) + x j5 * y j1 * 0) + x j5 * y j2 * 0) + x j5 * y j3 * 0) + x j5 * y j4 * 0) + x j5 * y j5 * 0) = _
  repeat rw [rmul_zero]
  repeat rw [radd_zero]
  repeat rw [CRing.zero_add]
  repeat rw [rmul_one]

theorem m33_2 (x y : Fin 6 → K) : bil (jTK K 3 3) x y j2 = x j0 * y j2 + x j1 * y j1 + x j2 * y j0 := by
  show ∑ i, ∑ j, x i * y j * jTK K 3 3 i j j2 = _
  rw [sum6, sum6, sum6, sum6, sum6, sum6, sum6]
  show (((((((((((x j0 * y j0 * 0) + x j0 * y j1 * 0) + x j0 * y j2 * 1) + x j0 * y j3 * 0) + x j0 * y j4 * 0) + x j0 * y j5 * 0)) + ((((((x j1 * y j0 * 0) + x j1 * y j1 * 1) + x j1 * y j2 * 0) + x j1 * y j3 * 0) + x j1 * y j4 * 0) + x j1 * y j5 * 0)) + ((((((x j2 * y j0 * 1) + x j2 * y j1 * 0) + x j2 * y j2 * 0) + x j2 * y j3 * 0) + x j2 * y j4 * 0) + x j2 * y j5 * 0)) + ((((((x j3 * y j0 * 0) + x j3 * y j1 * 0) + x j3 * y j2 * 0) + x j3 * y j3 * 0) + x j3 * y j4 * 0) + x j3 * y j5 * 0)) + ((((((x j4 * y j0 * 0) + x j4 * y j1 * 0) + x j4 * y j2 * 0) + x j4 * y j3 * 0) + x j4 * y j4 * 0) + x j4 * y j5 * 0)) + ((((((x j5 * y j0 * 0) + x j5 * y j1 * 0) + x j5 * y j2 * 0) + x j5 * y j3 * 0) + x j5 * y j4 * 0) + x j5 * y j5 * 0) = _
  repeat rw [rmul_zero]
  repeat rw [radd_zero]
  repeat rw [CRing.zero_add]
  repeat rw [rmul_one]

theorem m33_3 (x y : Fin 6 → K) : bil (jTK K 3 3) x y j3 = x j0 * y j3 + x j3 * y j0 := by
  show ∑ i, ∑ j, x i * y j * jTK K 3 3 i j j3 = _
  rw [sum6, sum6, sum6, sum6, sum6, sum6, sum6]
  show (((((((((((x j0 * y j0 * 0) + x j0 * y j1 * 0) + x j0 * y j2 * 0) + x j0 * y j3 * 1) + x j0 * y j4 * 0) + x j0 * y j5 * 0)) + ((((((x j1 * y j0 * 0) + x j1 * y j1 * 0) + x j1 * y j2 * 0) + x j1 * y j3 * 0) + x j1 * y j4 * 0) + x j1 * y j5 * 0)) + ((((((x j2 * y j0 * 0) + x j2 * y j1 * 0) + x j2 * y j2 * 0) + x j2 * y j3 * 0) + x j2 * y j4 * 0) + x j2 * y j5 * 0)) + ((((((x j3 * y j0 * 1) + x j3 * y j1 * 0) + x j3 * y j2 * 0) + x j3 * y j3 * 0) + x j3 * y j4 * 0) + x j3 * y j5 * 0)) + ((((((x j4 * y j0 * 0) + x j4 * y j1 * 0) + x j4 * y j2 * 0) + x j4 * y j3 * 0) + x j4 * y j4 * 0) + x j4 * y j5 * 0)) + ((((((x j5 * y j0 * 0) + x j5 * y j1 * 0) + x j5 * y j2 * 0) + x j5 * y j3 * 0) + x j5 * y j4 * 0) + x j5 * y j5 * 0) = _
  repeat rw [rmul_zero]
  repeat rw [radd_zero]
  repeat rw [CRing.zero_add]
  repeat rw [rmul_one]

theorem m33_4 (x y : Fin 6 → K) : bil (jTK K 3 3) x y j4 = x j0 * y j4 + x j1 * y j3 + x j3 * y j1 + x j4 * y j0 := by
  show ∑ i, ∑ j, x i * y j * jTK K 3 3 i j j4 = _
  rw [sum6, sum6, sum6, sum6, sum6, sum6, sum6]
  show (((((((((((x j0 * y j0 * 0) + x j0 * y j1 * 0) + x j0 * y j2 * 0) + x j0 * y j3 * 0) + x j0 * y j4 * 1) + x j0 * y j5 * 0)) + ((((((x j1 * y j0 * 0) + x j1 * y j1 * 0) + x j1 * y j2 * 0) + x j1 * y j3 * 1) + x j1 * y j4 * 0) + x j1 * y j5 * 0)) + ((((((x j2 * y j0 * 0) + x j2 * y j1 * 0) + x j2 * y j2 * 0) + x j2 * y j3 * 0) + x j2 * y j4 * 0) + x j2 * y j5 * 0)) + ((((((x j3 * y j0 * 0) + x j3 * y j1 * 1) + x j3 * y j2 * 0) + x j3 * y j3 * 0) + x j3 * y j4 * 0) + x j3 * y j5 * 0)) + ((((((x j4 * y j0 * 1) + x j4 * y j1 * 0) + x j4 * y j2 * 0) + x j4 * y j3 * 0) + x j4 * y j4 * 0) + x j4 * y j5 * 0)) + ((((((x j5 * y j0 * 0) + x j5 * y j1 * 0) + x j5 * y j2 * 0) + x j5 * y j3 * 0) + x j5 * y j4 * 0) + x j5 * y j5 * 0) = _
  repeat rw [rmul_zero]
  repeat rw [radd_zero]
  repeat rw [CRing.zero_add]
  repeat rw [rmul_one]

theorem m33_5 (x y : Fin 6 → K) : bil (jTK K 3 3) x y j5 = x j0 * y j5 + x j1 * y j4 + x j2 * y j3 + x j3 * y j2 + x j4 * y j1 + x j5 * y j0 := by
  show ∑ i, ∑ j, x i * y j * jTK K 3 3 i j j5 = _
  rw [sum6, sum6, sum6, sum6, sum6, sum6, sum6]
  show (((((((((((x j0 * y j0 * 0) + x j0 * y j1 * 0) + x j0 * y j2 * 0) + x j0 * y j3 * 0) + x j0 * y j4 * 0) + x j0 * y j5 * 1)) + ((((((x j1 * y j0 * 0) + x j1 * y j1 * 0) + x j1 * y j2 * 0) + x j1 * y j3 * 0) + x j1 * y j4 * 1) + x j1 * y j5 * 0)) + ((((((x j2 * y j0 * 0) + x j2 * y j1 * 0) + x j2 * y j2 * 0) + x j2 * y j3 * 1) + x j2 * y j4 * 0) + x j2 * y j5 * 0)) + ((((((x j3 * y j0 * 0) + x j3 * y j1 * 0) + x j3 * y j2 * 1) + x j3 * y j3 * 0) + x j3 * y j4 * 0) + x j3 * y j5 * 0)) + ((((((x j4 * y j0 * 0) + x j4 * y j1 * 1) + x j4 * y j2 * 0) + x j4 * y j3 * 0) + x j4 * y j4 * 0) + x j4 * y j5 * 0)) + ((((((x j5 * y j0 * 1) + x j5 * y j1 * 0) + x j5 * y j2 * 0) + x j5 * y j3 * 0) + x j5 * y j4 * 0) + x j5 * y j5 * 0) = _
  repeat rw [rmul_zero]
  repeat rw [radd_zero]
  repeat rw [CRing.zero_add]
  repeat rw [rmul_one]

def inv33 (y : Fin 6 → K) : Fin 6 → K :=
  v6 (FieldOps.inv (y j0)) (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j2 * (FieldOps.inv (y j0))))) (-((FieldOps.inv (y j0)) * (y j3 * (FieldOps.inv (y j0))))) (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j3 * (FieldOps.inv (y j0))))) + y j3 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j4 * (FieldOps.inv (y j0))))) (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j3 * (FieldOps.inv (y j0))))) + y j3 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j4 * (FieldOps.inv (y j0))))) + y j2 * (-((FieldOps.inv (y j0)) * (y j3 * (FieldOps.inv (y j0))))) + y j3 * (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j2 * (FieldOps.inv (y j0))))) + y j4 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j5 * (FieldOps.inv (y j0)))))

set_option synthInstance.maxSize 1024 in
theorem inv33_spec (y : Fin 6 → K) (hy : y j0 ≠ 0) : ∀ k, bil (jTK K 3 3) (inv33 y) y k = ev j0 k := by
  have h : FieldOps.inv (y j0) * y j0 = 1 := finv_mul hy
  apply forall6
  · rw [m33_0, ev0_0']; exact h
  · rw [m33_1, ev0_1']
    show (FieldOps.inv (y j0)) * y j1 + (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) * y j0 = 0
    have e : (FieldOps.inv (y j0)) * y j1 + (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) * y j0 = (y j1 * (FieldOps.inv (y j0))) * (1 - (FieldOps.inv (y j0)) * y j0) := by ring
    rw [e, h, rsub_self, rmul_zero]
  · rw [m33_2, ev0_2']
    show (FieldOps.inv (y j0)) * y j2 + (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) * y j1 + (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j2 * (FieldOps.inv (y j0))))) * y j0 = 0
    have e : (FieldOps.inv (y j0)) * y j2 + (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) * y j1 + (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j2 * (FieldOps.inv (y j0))))) * y j0 = (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j2 * (FieldOps.inv (y j0))) * (1 - (FieldOps.inv (y j0)) * y j0) := by ring
    rw [e, h, rsub_self, rmul_zero]
  · rw [m33_3, ev0_3']
    show (FieldOps.inv (y j0)) * y j3 + (-((FieldOps.inv (y j0)) * (y j3 * (FieldOps.inv (y j0))))) * y j0 = 0
    have e : (FieldOps.inv (y j0)) * y j3 + (-((FieldOps.inv (y j0)) * (y j3 * (FieldOps.inv (y j0))))) * y j0 = (y j3 * (FieldOps.inv (y j0))) * (1 - (FieldOps.inv (y j0)) * y j0) := by ring
    rw [e, h, rsub_self, rmul_zero]
  · rw [m33_4, ev0_4']
    show (FieldOps.inv (y j0)) * y j4 + (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) * y j3 + (-((FieldOps.inv (y j0)) * (y j3 * (FieldOps.inv (y j0))))) * y j1 + (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j3 * (FieldOps.inv (y j0))))) + y j3 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j4 * (FieldOps.inv (y j0))))) * y j0 = 0
    have e : (FieldOps.inv (y j0)) * y j4 + (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) * y j3 + (-((FieldOps.inv (y j0)) * (y j3 * (FieldOps.inv (y j0))))) * y j1 + (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j3 * (FieldOps.inv (y j0))))) + y j3 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j4 * (FieldOps.inv (y j0))))) * y j0 = (y j1 * (-((FieldOps.inv (y j0)) * (y j3 * (FieldOps.inv (y j0))))) + y j3 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j4 * (FieldOps.inv (y j0))) * (1 - (FieldOps.inv (y j0)) * y j0) := by ring
    rw [e, h, rsub_self, rmul_zero]
  · rw [m33_5, ev0_5']
    show (FieldOps.inv (y j0)) * y j5 + (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) * y j4 + (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j2 * (FieldOps.inv (y j0))))) * y j3 + (-((FieldOps.inv (y j0)) * (y j3 * (FieldOps.inv (y j0))))) * y j2 + (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j3 * (FieldOps.inv (y j0))))) + y j3 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j4 * (FieldOps.inv (y j0))))) * y j1 + (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j3 * (FieldOps.inv (y j0))))) + y j3 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j4 * (FieldOps.inv (y j0))))) + y j2 * (-((FieldOps.inv (y j0)) * (y j3 * (FieldOps.inv (y j0))))) + y j3 * (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j2 * (FieldOps.inv (y j0))))) + y j4 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j5 * (FieldOps.inv (y j0))))) * y j0 = 0
    have e : (FieldOps.inv (y j0)) * y j5 + (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) * y j4 + (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j2 * (FieldOps.inv (y j0))))) * y j3 + (-((FieldOps.inv (y j0)) * (y j3 * (FieldOps.inv (y j0))))) * y j2 + (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j3 * (FieldOps.inv (y j0))))) + y j3 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j4 * (FieldOps.inv (y j0))))) * y j1 + (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j3 * (FieldOps.inv (y j0))))) + y j3 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j4 * (FieldOps.inv (y j0))))) + y j2 * (-((FieldOps.inv (y j0)) * (y j3 * (FieldOps.inv (y j0))))) + y j3 * (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j2 * (FieldOps.inv (y j0))))) + y j4 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j5 * (FieldOps.inv (y j0))))) * y j0 = (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j3 * (FieldOps.inv (y j0))))) + y j3 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j4 * (FieldOps.inv (y j0))))) + y j2 * (-((FieldOps.inv (y j0)) * (y j3 * (FieldOps.inv (y j0))))) + y j3 * (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j2 * (FieldOps.inv (y j0))))) + y j4 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j5 * (FieldOps.inv (y j0))) * (1 - (FieldOps.inv (y j0)) * y j0) := by ring
    rw [e, h, rsub_self, rmul_zero]

def E33 : Fin 6 → Fin 5 → K := fun l k => ev k.succ l

theorem mvE33_fz (z : Fin 5 → K) : mv E33 z fz = 0 :=
  sum_eq_zero (fun k => by
    show ev k.succ fz * z k = 0
    rw [show ev k.succ (fz : Fin 6) = (0 : K) from ite_eq_right (fz_ne_succ k), rzero_mul])

theorem mvE33_succ (z : Fin 5 → K) (j : Fin 5) : mv E33 z j.succ = z j := by
  show ∑ k, E33 j.succ k * z k = z j
  refine (sum_single j _ (fun k hk => ?_)).trans ?_
  · show ev k.succ j.succ * z k = 0
    rw [show ev k.succ j.succ = (0 : K) from ite_eq_right (fun e => hk (fin_succ_inj e).symm), rzero_mul]
  · show ev j.succ j.succ * z j = z j
    rw [show ev j.succ j.succ = (1 : K) from ite_eq_left rfl, CRing.one_mul]

theorem calg33 : CAlg (jTK K 3 3) (ev j0) (ev j0) E33 where
  hA := tv_assoc (Nat.le_refl 3) rfl
  hC := fun x y l => tv_comm 3 3 (3+3) x y l
  hU := tv_unit (Nat.succ_le_succ (Nat.zero_le 2)) rfl (Nat.zero_lt_succ 5)
  hθe := (dot_ev_left (ev j0) j0).trans ev0_0'
  hθm := fun x y => by rw [dot_ev_left, dot_ev_left, dot_ev_left, m33_0]
  hinv := fun x hx => ⟨inv33 x, inv33_spec x (fun h => hx ((dot_ev_left x j0).trans h))⟩
  hEθ := fun z => (dot_ev_left _ j0).trans (mvE33_fz z)
  hEi := fun z hz j => (mvE33_succ z j).symm.trans (hz j.succ)
  hEs := fun x hx => by
    refine ⟨fun k => x k.succ, fun l => ?_⟩
    cases fin_cases0 l with
    | inl e => rw [e, mvE33_fz]; exact (dot_ev_left x j0).symm.trans hx
    | inr e => obtain ⟨j, rfl⟩ := e; rw [mvE33_succ]

end

end LocalAlgebraRank.Jsk
