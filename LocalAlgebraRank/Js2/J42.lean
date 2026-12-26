import LocalAlgebraRank.Js2.Lemma3

/-!
# `LocalAlgebraRank.Js2.J42`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.Js2
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit LocalAlgebraRank.NilPeel LocalAlgebraRank.TightPlusOne

abbrev j0 : Fin 6 := ⟨0, by decide⟩
abbrev j1 : Fin 6 := ⟨1, by decide⟩
abbrev j2 : Fin 6 := ⟨2, by decide⟩
abbrev j3 : Fin 6 := ⟨3, by decide⟩
abbrev j4 : Fin 6 := ⟨4, by decide⟩
abbrev j5 : Fin 6 := ⟨5, by decide⟩

section
variable {K : Type} [Field' K]

theorem sum6 (f : Fin 6 → K) : ∑ i, f i = f j0 + f j1 + f j2 + f j3 + f j4 + f j5 := by
  show f j0 + (f j1 + (f j2 + (f j3 + (f j4 + (f j5 + 0))))) = _
  rw [radd_zero, ← CRing.add_assoc, ← CRing.add_assoc, ← CRing.add_assoc, ← CRing.add_assoc]

theorem m42_0 (x y : Fin 6 → K) : bil (jT K 4) x y j0 = x j0 * y j0 := by
  show ∑ i, ∑ j, x i * y j * jT K 4 i j j0 = _
  rw [sum6, sum6, sum6, sum6, sum6, sum6, sum6]
  show (((((((((((x j0 * y j0 * 1) + x j0 * y j1 * 0) + x j0 * y j2 * 0) + x j0 * y j3 * 0) + x j0 * y j4 * 0) + x j0 * y j5 * 0)) + ((((((x j1 * y j0 * 0) + x j1 * y j1 * 0) + x j1 * y j2 * 0) + x j1 * y j3 * 0) + x j1 * y j4 * 0) + x j1 * y j5 * 0)) + ((((((x j2 * y j0 * 0) + x j2 * y j1 * 0) + x j2 * y j2 * 0) + x j2 * y j3 * 0) + x j2 * y j4 * 0) + x j2 * y j5 * 0)) + ((((((x j3 * y j0 * 0) + x j3 * y j1 * 0) + x j3 * y j2 * 0) + x j3 * y j3 * 0) + x j3 * y j4 * 0) + x j3 * y j5 * 0)) + ((((((x j4 * y j0 * 0) + x j4 * y j1 * 0) + x j4 * y j2 * 0) + x j4 * y j3 * 0) + x j4 * y j4 * 0) + x j4 * y j5 * 0)) + ((((((x j5 * y j0 * 0) + x j5 * y j1 * 0) + x j5 * y j2 * 0) + x j5 * y j3 * 0) + x j5 * y j4 * 0) + x j5 * y j5 * 0) = _
  repeat rw [rmul_zero]
  repeat rw [radd_zero]
  repeat rw [CRing.zero_add]
  repeat rw [rmul_one]

theorem m42_1 (x y : Fin 6 → K) : bil (jT K 4) x y j1 = x j0 * y j1 + x j1 * y j0 := by
  show ∑ i, ∑ j, x i * y j * jT K 4 i j j1 = _
  rw [sum6, sum6, sum6, sum6, sum6, sum6, sum6]
  show (((((((((((x j0 * y j0 * 0) + x j0 * y j1 * 1) + x j0 * y j2 * 0) + x j0 * y j3 * 0) + x j0 * y j4 * 0) + x j0 * y j5 * 0)) + ((((((x j1 * y j0 * 1) + x j1 * y j1 * 0) + x j1 * y j2 * 0) + x j1 * y j3 * 0) + x j1 * y j4 * 0) + x j1 * y j5 * 0)) + ((((((x j2 * y j0 * 0) + x j2 * y j1 * 0) + x j2 * y j2 * 0) + x j2 * y j3 * 0) + x j2 * y j4 * 0) + x j2 * y j5 * 0)) + ((((((x j3 * y j0 * 0) + x j3 * y j1 * 0) + x j3 * y j2 * 0) + x j3 * y j3 * 0) + x j3 * y j4 * 0) + x j3 * y j5 * 0)) + ((((((x j4 * y j0 * 0) + x j4 * y j1 * 0) + x j4 * y j2 * 0) + x j4 * y j3 * 0) + x j4 * y j4 * 0) + x j4 * y j5 * 0)) + ((((((x j5 * y j0 * 0) + x j5 * y j1 * 0) + x j5 * y j2 * 0) + x j5 * y j3 * 0) + x j5 * y j4 * 0) + x j5 * y j5 * 0) = _
  repeat rw [rmul_zero]
  repeat rw [radd_zero]
  repeat rw [CRing.zero_add]
  repeat rw [rmul_one]

theorem m42_2 (x y : Fin 6 → K) : bil (jT K 4) x y j2 = x j0 * y j2 + x j1 * y j1 + x j2 * y j0 := by
  show ∑ i, ∑ j, x i * y j * jT K 4 i j j2 = _
  rw [sum6, sum6, sum6, sum6, sum6, sum6, sum6]
  show (((((((((((x j0 * y j0 * 0) + x j0 * y j1 * 0) + x j0 * y j2 * 1) + x j0 * y j3 * 0) + x j0 * y j4 * 0) + x j0 * y j5 * 0)) + ((((((x j1 * y j0 * 0) + x j1 * y j1 * 1) + x j1 * y j2 * 0) + x j1 * y j3 * 0) + x j1 * y j4 * 0) + x j1 * y j5 * 0)) + ((((((x j2 * y j0 * 1) + x j2 * y j1 * 0) + x j2 * y j2 * 0) + x j2 * y j3 * 0) + x j2 * y j4 * 0) + x j2 * y j5 * 0)) + ((((((x j3 * y j0 * 0) + x j3 * y j1 * 0) + x j3 * y j2 * 0) + x j3 * y j3 * 0) + x j3 * y j4 * 0) + x j3 * y j5 * 0)) + ((((((x j4 * y j0 * 0) + x j4 * y j1 * 0) + x j4 * y j2 * 0) + x j4 * y j3 * 0) + x j4 * y j4 * 0) + x j4 * y j5 * 0)) + ((((((x j5 * y j0 * 0) + x j5 * y j1 * 0) + x j5 * y j2 * 0) + x j5 * y j3 * 0) + x j5 * y j4 * 0) + x j5 * y j5 * 0) = _
  repeat rw [rmul_zero]
  repeat rw [radd_zero]
  repeat rw [CRing.zero_add]
  repeat rw [rmul_one]

theorem m42_3 (x y : Fin 6 → K) : bil (jT K 4) x y j3 = x j0 * y j3 + x j1 * y j2 + x j2 * y j1 + x j3 * y j0 := by
  show ∑ i, ∑ j, x i * y j * jT K 4 i j j3 = _
  rw [sum6, sum6, sum6, sum6, sum6, sum6, sum6]
  show (((((((((((x j0 * y j0 * 0) + x j0 * y j1 * 0) + x j0 * y j2 * 0) + x j0 * y j3 * 1) + x j0 * y j4 * 0) + x j0 * y j5 * 0)) + ((((((x j1 * y j0 * 0) + x j1 * y j1 * 0) + x j1 * y j2 * 1) + x j1 * y j3 * 0) + x j1 * y j4 * 0) + x j1 * y j5 * 0)) + ((((((x j2 * y j0 * 0) + x j2 * y j1 * 1) + x j2 * y j2 * 0) + x j2 * y j3 * 0) + x j2 * y j4 * 0) + x j2 * y j5 * 0)) + ((((((x j3 * y j0 * 1) + x j3 * y j1 * 0) + x j3 * y j2 * 0) + x j3 * y j3 * 0) + x j3 * y j4 * 0) + x j3 * y j5 * 0)) + ((((((x j4 * y j0 * 0) + x j4 * y j1 * 0) + x j4 * y j2 * 0) + x j4 * y j3 * 0) + x j4 * y j4 * 0) + x j4 * y j5 * 0)) + ((((((x j5 * y j0 * 0) + x j5 * y j1 * 0) + x j5 * y j2 * 0) + x j5 * y j3 * 0) + x j5 * y j4 * 0) + x j5 * y j5 * 0) = _
  repeat rw [rmul_zero]
  repeat rw [radd_zero]
  repeat rw [CRing.zero_add]
  repeat rw [rmul_one]

theorem m42_4 (x y : Fin 6 → K) : bil (jT K 4) x y j4 = x j0 * y j4 + x j4 * y j0 := by
  show ∑ i, ∑ j, x i * y j * jT K 4 i j j4 = _
  rw [sum6, sum6, sum6, sum6, sum6, sum6, sum6]
  show (((((((((((x j0 * y j0 * 0) + x j0 * y j1 * 0) + x j0 * y j2 * 0) + x j0 * y j3 * 0) + x j0 * y j4 * 1) + x j0 * y j5 * 0)) + ((((((x j1 * y j0 * 0) + x j1 * y j1 * 0) + x j1 * y j2 * 0) + x j1 * y j3 * 0) + x j1 * y j4 * 0) + x j1 * y j5 * 0)) + ((((((x j2 * y j0 * 0) + x j2 * y j1 * 0) + x j2 * y j2 * 0) + x j2 * y j3 * 0) + x j2 * y j4 * 0) + x j2 * y j5 * 0)) + ((((((x j3 * y j0 * 0) + x j3 * y j1 * 0) + x j3 * y j2 * 0) + x j3 * y j3 * 0) + x j3 * y j4 * 0) + x j3 * y j5 * 0)) + ((((((x j4 * y j0 * 1) + x j4 * y j1 * 0) + x j4 * y j2 * 0) + x j4 * y j3 * 0) + x j4 * y j4 * 0) + x j4 * y j5 * 0)) + ((((((x j5 * y j0 * 0) + x j5 * y j1 * 0) + x j5 * y j2 * 0) + x j5 * y j3 * 0) + x j5 * y j4 * 0) + x j5 * y j5 * 0) = _
  repeat rw [rmul_zero]
  repeat rw [radd_zero]
  repeat rw [CRing.zero_add]
  repeat rw [rmul_one]

theorem m42_5 (x y : Fin 6 → K) : bil (jT K 4) x y j5 = x j0 * y j5 + x j1 * y j4 + x j4 * y j1 + x j5 * y j0 := by
  show ∑ i, ∑ j, x i * y j * jT K 4 i j j5 = _
  rw [sum6, sum6, sum6, sum6, sum6, sum6, sum6]
  show (((((((((((x j0 * y j0 * 0) + x j0 * y j1 * 0) + x j0 * y j2 * 0) + x j0 * y j3 * 0) + x j0 * y j4 * 0) + x j0 * y j5 * 1)) + ((((((x j1 * y j0 * 0) + x j1 * y j1 * 0) + x j1 * y j2 * 0) + x j1 * y j3 * 0) + x j1 * y j4 * 1) + x j1 * y j5 * 0)) + ((((((x j2 * y j0 * 0) + x j2 * y j1 * 0) + x j2 * y j2 * 0) + x j2 * y j3 * 0) + x j2 * y j4 * 0) + x j2 * y j5 * 0)) + ((((((x j3 * y j0 * 0) + x j3 * y j1 * 0) + x j3 * y j2 * 0) + x j3 * y j3 * 0) + x j3 * y j4 * 0) + x j3 * y j5 * 0)) + ((((((x j4 * y j0 * 0) + x j4 * y j1 * 1) + x j4 * y j2 * 0) + x j4 * y j3 * 0) + x j4 * y j4 * 0) + x j4 * y j5 * 0)) + ((((((x j5 * y j0 * 1) + x j5 * y j1 * 0) + x j5 * y j2 * 0) + x j5 * y j3 * 0) + x j5 * y j4 * 0) + x j5 * y j5 * 0) = _
  repeat rw [rmul_zero]
  repeat rw [radd_zero]
  repeat rw [CRing.zero_add]
  repeat rw [rmul_one]

theorem forall6 {P : Fin 6 → Prop} (h0 : P j0) (h1 : P j1) (h2 : P j2) (h3 : P j3) (h4 : P j4)
    (h5 : P j5) : ∀ k, P k := by
  intro k
  cases fin_cases0 k with
  | inl e => rw [e]; exact h0
  | inr e =>
    obtain ⟨k₁, rfl⟩ := e
    cases fin_cases0 k₁ with
    | inl e => rw [e]; exact h1
    | inr e =>
      obtain ⟨k2, rfl⟩ := e
      cases fin_cases0 k2 with
      | inl e => rw [e]; exact h2
      | inr e =>
        obtain ⟨k3, rfl⟩ := e
        cases fin_cases0 k3 with
        | inl e => rw [e]; exact h3
        | inr e =>
          obtain ⟨k4, rfl⟩ := e
          cases fin_cases0 k4 with
          | inl e => rw [e]; exact h4
          | inr e =>
            obtain ⟨k5, rfl⟩ := e
            cases fin_cases0 k5 with
            | inl e => rw [e]; exact h5
            | inr e => obtain ⟨k6, _⟩ := e; exact k6.elim0

def v6 (a b c d f g : K) : Fin 6 → K := fun k =>
  if k.val = 0 then a else if k.val = 1 then b else if k.val = 2 then c else if k.val = 3 then d
  else if k.val = 4 then f else g

theorem ev0_0' : (ev j0 j0 : K) = 1 := ite_eq_left rfl
theorem ev0_1' : (ev j0 j1 : K) = 0 := ite_eq_right (by decide)
theorem ev0_2' : (ev j0 j2 : K) = 0 := ite_eq_right (by decide)
theorem ev0_3' : (ev j0 j3 : K) = 0 := ite_eq_right (by decide)
theorem ev0_4' : (ev j0 j4 : K) = 0 := ite_eq_right (by decide)
theorem ev0_5' : (ev j0 j5 : K) = 0 := ite_eq_right (by decide)

def inv42 (y : Fin 6 → K) : Fin 6 → K :=
  v6 (FieldOps.inv (y j0)) (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j2 * (FieldOps.inv (y j0))))) (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j2 * (FieldOps.inv (y j0))))) + y j2 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j3 * (FieldOps.inv (y j0))))) (-((FieldOps.inv (y j0)) * (y j4 * (FieldOps.inv (y j0))))) (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j4 * (FieldOps.inv (y j0))))) + y j4 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j5 * (FieldOps.inv (y j0)))))

set_option synthInstance.maxSize 1024 in
theorem inv42_spec (y : Fin 6 → K) (hy : y j0 ≠ 0) : ∀ k, bil (jT K 4) (inv42 y) y k = ev j0 k := by
  have h : FieldOps.inv (y j0) * y j0 = 1 := finv_mul hy
  apply forall6
  · rw [m42_0, ev0_0']; exact h
  · rw [m42_1, ev0_1']
    show (FieldOps.inv (y j0)) * y j1 + (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) * y j0 = 0
    have e : (FieldOps.inv (y j0)) * y j1 + (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) * y j0 = (y j1 * (FieldOps.inv (y j0))) * (1 - (FieldOps.inv (y j0)) * y j0) := by ring
    rw [e, h, rsub_self, rmul_zero]
  · rw [m42_2, ev0_2']
    show (FieldOps.inv (y j0)) * y j2 + (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) * y j1 + (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j2 * (FieldOps.inv (y j0))))) * y j0 = 0
    have e : (FieldOps.inv (y j0)) * y j2 + (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) * y j1 + (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j2 * (FieldOps.inv (y j0))))) * y j0 = (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j2 * (FieldOps.inv (y j0))) * (1 - (FieldOps.inv (y j0)) * y j0) := by ring
    rw [e, h, rsub_self, rmul_zero]
  · rw [m42_3, ev0_3']
    show (FieldOps.inv (y j0)) * y j3 + (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) * y j2 + (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j2 * (FieldOps.inv (y j0))))) * y j1 + (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j2 * (FieldOps.inv (y j0))))) + y j2 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j3 * (FieldOps.inv (y j0))))) * y j0 = 0
    have e : (FieldOps.inv (y j0)) * y j3 + (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) * y j2 + (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j2 * (FieldOps.inv (y j0))))) * y j1 + (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j2 * (FieldOps.inv (y j0))))) + y j2 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j3 * (FieldOps.inv (y j0))))) * y j0 = (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j2 * (FieldOps.inv (y j0))))) + y j2 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j3 * (FieldOps.inv (y j0))) * (1 - (FieldOps.inv (y j0)) * y j0) := by ring
    rw [e, h, rsub_self, rmul_zero]
  · rw [m42_4, ev0_4']
    show (FieldOps.inv (y j0)) * y j4 + (-((FieldOps.inv (y j0)) * (y j4 * (FieldOps.inv (y j0))))) * y j0 = 0
    have e : (FieldOps.inv (y j0)) * y j4 + (-((FieldOps.inv (y j0)) * (y j4 * (FieldOps.inv (y j0))))) * y j0 = (y j4 * (FieldOps.inv (y j0))) * (1 - (FieldOps.inv (y j0)) * y j0) := by ring
    rw [e, h, rsub_self, rmul_zero]
  · rw [m42_5, ev0_5']
    show (FieldOps.inv (y j0)) * y j5 + (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) * y j4 + (-((FieldOps.inv (y j0)) * (y j4 * (FieldOps.inv (y j0))))) * y j1 + (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j4 * (FieldOps.inv (y j0))))) + y j4 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j5 * (FieldOps.inv (y j0))))) * y j0 = 0
    have e : (FieldOps.inv (y j0)) * y j5 + (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) * y j4 + (-((FieldOps.inv (y j0)) * (y j4 * (FieldOps.inv (y j0))))) * y j1 + (-((FieldOps.inv (y j0)) * (y j1 * (-((FieldOps.inv (y j0)) * (y j4 * (FieldOps.inv (y j0))))) + y j4 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j5 * (FieldOps.inv (y j0))))) * y j0 = (y j1 * (-((FieldOps.inv (y j0)) * (y j4 * (FieldOps.inv (y j0))))) + y j4 * (-((FieldOps.inv (y j0)) * (y j1 * (FieldOps.inv (y j0))))) + y j5 * (FieldOps.inv (y j0))) * (1 - (FieldOps.inv (y j0)) * y j0) := by ring
    rw [e, h, rsub_self, rmul_zero]

def E42 : Fin 6 → Fin 5 → K := fun l k => ev k.succ l

theorem mvE42_fz (z : Fin 5 → K) : mv E42 z fz = 0 :=
  sum_eq_zero (fun k => by
    show ev k.succ fz * z k = 0
    rw [show ev k.succ (fz : Fin 6) = (0 : K) from ite_eq_right (fz_ne_succ k), rzero_mul])

theorem mvE42_succ (z : Fin 5 → K) (j : Fin 5) : mv E42 z j.succ = z j := by
  show ∑ k, E42 j.succ k * z k = z j
  refine (sum_single j _ (fun k hk => ?_)).trans ?_
  · show ev k.succ j.succ * z k = 0
    rw [show ev k.succ j.succ = (0 : K) from ite_eq_right (fun e => hk (fin_succ_inj e).symm), rzero_mul]
  · show ev j.succ j.succ * z j = z j
    rw [show ev j.succ j.succ = (1 : K) from ite_eq_left rfl, CRing.one_mul]

theorem calg42 : CAlg (jT K 4) (ev j0) (ev j0) E42 where
  hA := jT_assoc (Nat.le_succ_of_le (Nat.le_succ 2))
  hC := jT_comm 4
  hU := jT_unit (Nat.succ_le_succ (Nat.zero_le 3))
  hθe := (dot_ev_left (ev j0) j0).trans ev0_0'
  hθm := fun x y => by rw [dot_ev_left, dot_ev_left, dot_ev_left, m42_0]
  hinv := fun x hx => ⟨inv42 x, inv42_spec x (fun h => hx ((dot_ev_left x j0).trans h))⟩
  hEθ := fun z => (dot_ev_left _ j0).trans (mvE42_fz z)
  hEi := fun z hz j => (mvE42_succ z j).symm.trans (hz j.succ)
  hEs := fun x hx => by
    refine ⟨fun k => x k.succ, fun l => ?_⟩
    cases fin_cases0 l with
    | inl e => rw [e, mvE42_fz]; exact (dot_ev_left x j0).symm.trans hx
    | inr e => obtain ⟨j, rfl⟩ := e; rw [mvE42_succ]

end

end LocalAlgebraRank.Js2
