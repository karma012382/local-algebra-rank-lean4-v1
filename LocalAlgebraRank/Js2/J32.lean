import LocalAlgebraRank.Js2.Core
import LocalAlgebraRank.Js2.Alg

/-!
# `LocalAlgebraRank.Js2.J32`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.Js2
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit LocalAlgebraRank.NilPeel LocalAlgebraRank.TightPlusOne

abbrev q0 : Fin 5 := ⟨0, by decide⟩
abbrev q1 : Fin 5 := ⟨1, by decide⟩
abbrev q2 : Fin 5 := ⟨2, by decide⟩
abbrev q3 : Fin 5 := ⟨3, by decide⟩
abbrev q4 : Fin 5 := ⟨4, by decide⟩

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [CRing F]

theorem sum_split2 {k₁ k2 r : Nat} (g1 : Fin k₁ → Fin r) (g2 : Fin k2 → Fin r)
    (h1 : ∀ i j, g1 i = g1 j → i = j) (h2 : ∀ i j, g2 i = g2 j → i = j) (h12 : ∀ i j, g1 i ≠ g2 j)
    (hcov : ∀ t, img g1 t = true ∨ img g2 t = true) (f : Fin r → F) :
    ∑ t, f t = ∑ i, f (g1 i) + ∑ j, f (g2 j) := by
  have hpt : ∀ t, f t = ∑ i, (if g1 i = t then f t else 0) + ∑ j, (if g2 j = t then f t else 0) := by
    intro t
    cases hcov t with
    | inl e1 =>
      obtain ⟨i0, hi0⟩ := img_true e1
      rw [sum_single i0 _ (fun i hi => ite_eq_right (fun e => hi (h1 i i0 (e.trans hi0.symm)))),
        ite_eq_left hi0, sum_eq_zero (fun j => ite_eq_right (fun e => h12 i0 j (hi0.trans e.symm))),
        radd_zero]
    | inr e2 =>
      obtain ⟨j0, hj0⟩ := img_true e2
      rw [sum_single j0 _ (fun j hj => ite_eq_right (fun e => hj (h2 j j0 (e.trans hj0.symm)))),
        ite_eq_left hj0, sum_eq_zero (fun i => ite_eq_right (fun e => h12 i j0 (e.trans hj0.symm))),
        CRing.zero_add]
  rw [sum_congr hpt, sum_add, sum_comm, sum_comm (fun t j => if g2 j = t then f t else 0)]
  rw [sum_congr (fun i => sum_ite_eq' (g1 i) f), sum_congr (fun j => sum_ite_eq' (g2 j) f)]

end

section
variable {K : Type} [Field' K]

theorem sum5 (f : Fin 5 → K) : ∑ i, f i = f q0 + f q1 + f q2 + f q3 + f q4 := by
  show f q0 + (f q1 + (f q2 + (f q3 + (f q4 + 0)))) = _
  rw [radd_zero, ← CRing.add_assoc, ← CRing.add_assoc, ← CRing.add_assoc]

theorem m32_0 (x y : Fin 5 → K) : bil (jT K 3) x y q0 = x q0 * y q0 := by
  show ∑ i, ∑ j, x i * y j * jT K 3 i j q0 = _
  rw [sum5, sum5, sum5, sum5, sum5, sum5]
  show (((((((((x q0 * y q0 * 1) + x q0 * y q1 * 0) + x q0 * y q2 * 0) + x q0 * y q3 * 0) + x q0 * y q4 * 0)) + (((((x q1 * y q0 * 0) + x q1 * y q1 * 0) + x q1 * y q2 * 0) + x q1 * y q3 * 0) + x q1 * y q4 * 0)) + (((((x q2 * y q0 * 0) + x q2 * y q1 * 0) + x q2 * y q2 * 0) + x q2 * y q3 * 0) + x q2 * y q4 * 0)) + (((((x q3 * y q0 * 0) + x q3 * y q1 * 0) + x q3 * y q2 * 0) + x q3 * y q3 * 0) + x q3 * y q4 * 0)) + (((((x q4 * y q0 * 0) + x q4 * y q1 * 0) + x q4 * y q2 * 0) + x q4 * y q3 * 0) + x q4 * y q4 * 0) = _
  repeat rw [rmul_zero]
  repeat rw [radd_zero]
  repeat rw [CRing.zero_add]
  repeat rw [rmul_one]

theorem m32_1 (x y : Fin 5 → K) : bil (jT K 3) x y q1 = x q0 * y q1 + x q1 * y q0 := by
  show ∑ i, ∑ j, x i * y j * jT K 3 i j q1 = _
  rw [sum5, sum5, sum5, sum5, sum5, sum5]
  show (((((((((x q0 * y q0 * 0) + x q0 * y q1 * 1) + x q0 * y q2 * 0) + x q0 * y q3 * 0) + x q0 * y q4 * 0)) + (((((x q1 * y q0 * 1) + x q1 * y q1 * 0) + x q1 * y q2 * 0) + x q1 * y q3 * 0) + x q1 * y q4 * 0)) + (((((x q2 * y q0 * 0) + x q2 * y q1 * 0) + x q2 * y q2 * 0) + x q2 * y q3 * 0) + x q2 * y q4 * 0)) + (((((x q3 * y q0 * 0) + x q3 * y q1 * 0) + x q3 * y q2 * 0) + x q3 * y q3 * 0) + x q3 * y q4 * 0)) + (((((x q4 * y q0 * 0) + x q4 * y q1 * 0) + x q4 * y q2 * 0) + x q4 * y q3 * 0) + x q4 * y q4 * 0) = _
  repeat rw [rmul_zero]
  repeat rw [radd_zero]
  repeat rw [CRing.zero_add]
  repeat rw [rmul_one]

theorem m32_2 (x y : Fin 5 → K) : bil (jT K 3) x y q2 = x q0 * y q2 + x q1 * y q1 + x q2 * y q0 := by
  show ∑ i, ∑ j, x i * y j * jT K 3 i j q2 = _
  rw [sum5, sum5, sum5, sum5, sum5, sum5]
  show (((((((((x q0 * y q0 * 0) + x q0 * y q1 * 0) + x q0 * y q2 * 1) + x q0 * y q3 * 0) + x q0 * y q4 * 0)) + (((((x q1 * y q0 * 0) + x q1 * y q1 * 1) + x q1 * y q2 * 0) + x q1 * y q3 * 0) + x q1 * y q4 * 0)) + (((((x q2 * y q0 * 1) + x q2 * y q1 * 0) + x q2 * y q2 * 0) + x q2 * y q3 * 0) + x q2 * y q4 * 0)) + (((((x q3 * y q0 * 0) + x q3 * y q1 * 0) + x q3 * y q2 * 0) + x q3 * y q3 * 0) + x q3 * y q4 * 0)) + (((((x q4 * y q0 * 0) + x q4 * y q1 * 0) + x q4 * y q2 * 0) + x q4 * y q3 * 0) + x q4 * y q4 * 0) = _
  repeat rw [rmul_zero]
  repeat rw [radd_zero]
  repeat rw [CRing.zero_add]
  repeat rw [rmul_one]

theorem m32_3 (x y : Fin 5 → K) : bil (jT K 3) x y q3 = x q0 * y q3 + x q3 * y q0 := by
  show ∑ i, ∑ j, x i * y j * jT K 3 i j q3 = _
  rw [sum5, sum5, sum5, sum5, sum5, sum5]
  show (((((((((x q0 * y q0 * 0) + x q0 * y q1 * 0) + x q0 * y q2 * 0) + x q0 * y q3 * 1) + x q0 * y q4 * 0)) + (((((x q1 * y q0 * 0) + x q1 * y q1 * 0) + x q1 * y q2 * 0) + x q1 * y q3 * 0) + x q1 * y q4 * 0)) + (((((x q2 * y q0 * 0) + x q2 * y q1 * 0) + x q2 * y q2 * 0) + x q2 * y q3 * 0) + x q2 * y q4 * 0)) + (((((x q3 * y q0 * 1) + x q3 * y q1 * 0) + x q3 * y q2 * 0) + x q3 * y q3 * 0) + x q3 * y q4 * 0)) + (((((x q4 * y q0 * 0) + x q4 * y q1 * 0) + x q4 * y q2 * 0) + x q4 * y q3 * 0) + x q4 * y q4 * 0) = _
  repeat rw [rmul_zero]
  repeat rw [radd_zero]
  repeat rw [CRing.zero_add]
  repeat rw [rmul_one]

theorem m32_4 (x y : Fin 5 → K) : bil (jT K 3) x y q4 = x q0 * y q4 + x q1 * y q3 + x q3 * y q1 + x q4 * y q0 := by
  show ∑ i, ∑ j, x i * y j * jT K 3 i j q4 = _
  rw [sum5, sum5, sum5, sum5, sum5, sum5]
  show (((((((((x q0 * y q0 * 0) + x q0 * y q1 * 0) + x q0 * y q2 * 0) + x q0 * y q3 * 0) + x q0 * y q4 * 1)) + (((((x q1 * y q0 * 0) + x q1 * y q1 * 0) + x q1 * y q2 * 0) + x q1 * y q3 * 1) + x q1 * y q4 * 0)) + (((((x q2 * y q0 * 0) + x q2 * y q1 * 0) + x q2 * y q2 * 0) + x q2 * y q3 * 0) + x q2 * y q4 * 0)) + (((((x q3 * y q0 * 0) + x q3 * y q1 * 1) + x q3 * y q2 * 0) + x q3 * y q3 * 0) + x q3 * y q4 * 0)) + (((((x q4 * y q0 * 1) + x q4 * y q1 * 0) + x q4 * y q2 * 0) + x q4 * y q3 * 0) + x q4 * y q4 * 0) = _
  repeat rw [rmul_zero]
  repeat rw [radd_zero]
  repeat rw [CRing.zero_add]
  repeat rw [rmul_one]

theorem forall5 {P : Fin 5 → Prop} (h0 : P q0) (h1 : P q1) (h2 : P q2) (h3 : P q3) (h4 : P q4) :
    ∀ k, P k := by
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
          | inr e => obtain ⟨k5, _⟩ := e; exact k5.elim0

def v5 (a b c d f : K) : Fin 5 → K := fun k =>
  if k.val = 0 then a else if k.val = 1 then b else if k.val = 2 then c else if k.val = 3 then d else f

theorem ev0_0 : (ev q0 q0 : K) = 1 := ite_eq_left rfl
theorem ev0_1 : (ev q0 q1 : K) = 0 := ite_eq_right (by decide)
theorem ev0_2 : (ev q0 q2 : K) = 0 := ite_eq_right (by decide)
theorem ev0_3 : (ev q0 q3 : K) = 0 := ite_eq_right (by decide)
theorem ev0_4 : (ev q0 q4 : K) = 0 := ite_eq_right (by decide)

def E32 : Fin 5 → Fin 4 → K := fun l k => ev k.succ l

theorem mvE32_fz (z : Fin 4 → K) : mv E32 z fz = 0 :=
  sum_eq_zero (fun k => by
    show ev k.succ fz * z k = 0
    rw [show ev k.succ (fz : Fin 5) = (0 : K) from ite_eq_right (fz_ne_succ k), rzero_mul])

theorem mvE32_succ (z : Fin 4 → K) (j : Fin 4) : mv E32 z j.succ = z j := by
  show ∑ k, E32 j.succ k * z k = z j
  refine (sum_single j _ (fun k hk => ?_)).trans ?_
  · show ev k.succ j.succ * z k = 0
    rw [show ev k.succ j.succ = (0 : K) from ite_eq_right (fun e => hk (fin_succ_inj e).symm), rzero_mul]
  · show ev j.succ j.succ * z j = z j
    rw [show ev j.succ j.succ = (1 : K) from ite_eq_left rfl, CRing.one_mul]

def inv32 (y : Fin 5 → K) : Fin 5 → K :=
  let i := FieldOps.inv (y q0)
  v5 i (-(y q1 * i * i)) (y q1 * y q1 * i * i * i - y q2 * i * i) (-(y q3 * i * i))
    (2 * y q1 * y q3 * i * i * i - y q4 * i * i)

theorem inv32_spec (y : Fin 5 → K) (hy : y q0 ≠ 0) : ∀ k, bil (jT K 3) (inv32 y) y k = ev q0 k := by
  have h : FieldOps.inv (y q0) * y q0 = 1 := finv_mul hy
  apply forall5
  · rw [m32_0, ev0_0]; exact h
  · rw [m32_1, ev0_1]
    show FieldOps.inv (y q0) * y q1 + (-(y q1 * FieldOps.inv (y q0) * FieldOps.inv (y q0))) * y q0 = 0
    have e : FieldOps.inv (y q0) * y q1 + (-(y q1 * FieldOps.inv (y q0) * FieldOps.inv (y q0))) * y q0
        = FieldOps.inv (y q0) * y q1 * (1 - FieldOps.inv (y q0) * y q0) := by ring
    rw [e, h, rsub_self, rmul_zero]
  · rw [m32_2, ev0_2]
    show FieldOps.inv (y q0) * y q2 + (-(y q1 * FieldOps.inv (y q0) * FieldOps.inv (y q0))) * y q1
      + (y q1 * y q1 * FieldOps.inv (y q0) * FieldOps.inv (y q0) * FieldOps.inv (y q0)
        - y q2 * FieldOps.inv (y q0) * FieldOps.inv (y q0)) * y q0 = 0
    have e : FieldOps.inv (y q0) * y q2 + (-(y q1 * FieldOps.inv (y q0) * FieldOps.inv (y q0))) * y q1
      + (y q1 * y q1 * FieldOps.inv (y q0) * FieldOps.inv (y q0) * FieldOps.inv (y q0)
        - y q2 * FieldOps.inv (y q0) * FieldOps.inv (y q0)) * y q0
        = (FieldOps.inv (y q0) * y q2 - y q1 * y q1 * FieldOps.inv (y q0) * FieldOps.inv (y q0))
          * (1 - FieldOps.inv (y q0) * y q0) := by ring
    rw [e, h, rsub_self, rmul_zero]
  · rw [m32_3, ev0_3]
    show FieldOps.inv (y q0) * y q3 + (-(y q3 * FieldOps.inv (y q0) * FieldOps.inv (y q0))) * y q0 = 0
    have e : FieldOps.inv (y q0) * y q3 + (-(y q3 * FieldOps.inv (y q0) * FieldOps.inv (y q0))) * y q0
        = FieldOps.inv (y q0) * y q3 * (1 - FieldOps.inv (y q0) * y q0) := by ring
    rw [e, h, rsub_self, rmul_zero]
  · rw [m32_4, ev0_4]
    show FieldOps.inv (y q0) * y q4 + (-(y q1 * FieldOps.inv (y q0) * FieldOps.inv (y q0))) * y q3
      + (-(y q3 * FieldOps.inv (y q0) * FieldOps.inv (y q0))) * y q1
      + (2 * y q1 * y q3 * FieldOps.inv (y q0) * FieldOps.inv (y q0) * FieldOps.inv (y q0)
        - y q4 * FieldOps.inv (y q0) * FieldOps.inv (y q0)) * y q0 = 0
    have e : FieldOps.inv (y q0) * y q4 + (-(y q1 * FieldOps.inv (y q0) * FieldOps.inv (y q0))) * y q3
      + (-(y q3 * FieldOps.inv (y q0) * FieldOps.inv (y q0))) * y q1
      + (2 * y q1 * y q3 * FieldOps.inv (y q0) * FieldOps.inv (y q0) * FieldOps.inv (y q0)
        - y q4 * FieldOps.inv (y q0) * FieldOps.inv (y q0)) * y q0
        = (FieldOps.inv (y q0) * y q4 - 2 * y q1 * y q3 * FieldOps.inv (y q0) * FieldOps.inv (y q0))
          * (1 - FieldOps.inv (y q0) * y q0) := by ring
    rw [e, h, rsub_self, rmul_zero]

theorem calg32 : CAlg (jT K 3) (ev q0) (ev q0) E32 where
  hA := jT_assoc (Nat.le_succ 2)
  hC := jT_comm 3
  hU := jT_unit (Nat.succ_le_succ (Nat.zero_le 2))
  hθe := (dot_ev_left (ev q0) q0).trans ev0_0
  hθm := fun x y => by rw [dot_ev_left, dot_ev_left, dot_ev_left, m32_0]
  hinv := fun x hx => ⟨inv32 x, inv32_spec x (fun h => hx ((dot_ev_left x q0).trans h))⟩
  hEθ := fun z => (dot_ev_left _ q0).trans (mvE32_fz z)
  hEi := fun z hz j => (mvE32_succ z j).symm.trans (hz j.succ)
  hEs := fun x hx => by
    refine ⟨fun k => x k.succ, fun l => ?_⟩
    cases fin_cases0 l with
    | inl e => rw [e, mvE32_fz]; exact (dot_ev_left x q0).symm.trans hx
    | inr e => obtain ⟨j, rfl⟩ := e; rw [mvE32_succ]

theorem noM32 (x v : Fin 5 → K) (A B C : K) (hx0 : x q0 = 0)
    (h : ∀ l, bil (jT K 3) x v l = A * x l + B * ev q0 l + C * v l) : x q1 * v q3 = x q3 * v q1 := by
  have h1 := h q1
  have h2 := h q2
  have h3 := h q3
  have h4 := h q4
  rw [m32_1, ev0_1, hx0] at h1
  rw [m32_2, ev0_2, hx0] at h2
  rw [m32_3, ev0_3, hx0] at h3
  rw [m32_4, ev0_4, hx0] at h4

  have i1 : (v q0 - A) * x q1 = C * v q1 := by
    have e : (v q0 - A) * x q1 = (0 * v q1 + x q1 * v q0) - (A * x q1 + B * 0) := by ring
    rw [e, h1]; ring
  have i3 : (v q0 - A) * x q3 = C * v q3 := by
    have e : (v q0 - A) * x q3 = (0 * v q3 + x q3 * v q0) - (A * x q3 + B * 0) := by ring
    rw [e, h3]; ring
  apply req_of_sub_zero
  have eD : (v q0 - A) * (x q1 * v q3 - x q3 * v q1) = 0 := by
    have e : (v q0 - A) * (x q1 * v q3 - x q3 * v q1)
        = v q3 * ((v q0 - A) * x q1) - v q1 * ((v q0 - A) * x q3) := by ring
    rw [e, i1, i3]; ring
  have eC : C * (x q1 * v q3 - x q3 * v q1) = 0 := by
    have e : C * (x q1 * v q3 - x q3 * v q1) = x q1 * (C * v q3) - x q3 * (C * v q1) := by ring
    rw [e, ← i1, ← i3]; ring
  cases fmul_eq_zero eD with
  | inr hΔ => exact hΔ
  | inl hD =>
    cases fmul_eq_zero eC with
    | inr hΔ => exact hΔ
    | inl hC =>
      have hA : A = v q0 := (req_of_sub_zero hD).symm

      have k2 : x q1 * v q1 = 0 := by
        have e : x q1 * v q1 = (0 * v q2 + x q1 * v q1 + x q2 * v q0) - (A * x q2 + B * 0 + C * v q2) := by
          rw [hA, hC]; ring
        rw [e, h2, rsub_self]
      have k4 : x q1 * v q3 + x q3 * v q1 = 0 := by
        have e : x q1 * v q3 + x q3 * v q1
            = (0 * v q4 + x q1 * v q3 + x q3 * v q1 + x q4 * v q0) - (A * x q4 + B * 0 + C * v q4) := by
          rw [hA, hC]; ring
        rw [e, h4, rsub_self]
      cases fmul_eq_zero k2 with
      | inl hx1 =>
        rw [hx1, rzero_mul, CRing.zero_add] at k4
        rw [hx1, k4]; ring
      | inr hv1 =>
        rw [hv1, rmul_zero, radd_zero] at k4
        rw [hv1, k4]; ring

theorem delta_comb {d : Nat} (c : Fin d → K) (xs : Fin d → Fin 5 → K) (z vt : Fin 5 → K)
    (hz : ∀ q, z q = ∑ i, c i * xs i q) (hΔ : ∀ i, xs i q1 * vt q3 = xs i q3 * vt q1) :
    z q1 * vt q3 - z q3 * vt q1 = 0 := by
  rw [hz q1, hz q3, ← sum_mul_right, ← sum_mul_right, ← sum_sub]
  refine sum_eq_zero (fun i => ?_)
  rw [CRing.mul_assoc, CRing.mul_assoc, hΔ i, rsub_self]

theorem bil_lin3_right {n : Nat} (T : Fin n → Fin n → Fin n → K) (x y1 y2 y3 : Fin n → K) (A B C : K) (k : Fin n) :
    bil T x (fun q => A * y1 q + B * y2 q + C * y3 q) k = A * bil T x y1 k + B * bil T x y2 k + C * bil T x y3 k := by
  show ∑ i, ∑ j, x i * (A * y1 j + B * y2 j + C * y3 j) * T i j k
    = A * (∑ i, ∑ j, x i * y1 j * T i j k) + B * (∑ i, ∑ j, x i * y2 j * T i j k) + C * (∑ i, ∑ j, x i * y3 j * T i j k)
  rw [← sum_mul_left, ← sum_mul_left, ← sum_mul_left, ← sum_add, ← sum_add]
  refine sum_congr (fun i => ?_)
  rw [← sum_mul_left, ← sum_mul_left, ← sum_mul_left, ← sum_add, ← sum_add]
  exact sum_congr (fun j => by ring)

theorem j32_no9 : ¬ LocalAlgebraRank.Foundations.BilinRankLE (bil (jT K 3)) 9 := by
  rintro ⟨u, v, w, hd⟩
  have H : CAlg (jT K 3) (ev q0) (ev q0) E32 := calg32
  obtain ⟨σ1, α, p, σ2, β, hσ1, hd1, hθα, hexp1, hp0, hθp, hσ2, hM2, hd2, hexp2⟩ := core_sel H hd
  have h12 : ∀ i j, σ1 i ≠ σ2 j := fun i j h => by
    have h' := hM2 j
    rw [← h, img_of] at h'
    exact Bool.noConfusion h'
  have hcov : ∀ t, img σ1 t = true ∨ img σ2 t = true := fun t => by
    cases e1 : img σ1 t with
    | true => exact Or.inl rfl
    | false => exact Or.inr (cover2 σ1 σ2 hσ1 hσ2 h12 (Nat.le_refl 9) t e1)

  have hR1 : ∀ x m l, bil (jT K 3) x (β m) l
      = ∑ k, LocalAlgebraRank.Foundations.dot (u (σ1 k)) x * LocalAlgebraRank.Foundations.dot (v (σ1 k)) (β m) * w (σ1 k) l + LocalAlgebraRank.Foundations.dot (u (σ2 m)) x * w (σ2 m) l := by
    intro x m l
    rw [hd, sum_split2 σ1 σ2 hσ1 hσ2 h12 hcov]
    have e : ∑ k, LocalAlgebraRank.Foundations.dot (u (σ2 k)) x * LocalAlgebraRank.Foundations.dot (v (σ2 k)) (β m) * w (σ2 k) l = LocalAlgebraRank.Foundations.dot (u (σ2 m)) x * w (σ2 m) l := by
      refine (sum_single m _ (fun k hk => by rw [hd2 k m, ite_eq_right hk, rmul_zero, rzero_mul])).trans ?_
      rw [hd2 m m, ite_eq_left rfl, rmul_one]
    rw [e]
  have hR1a : ∀ i m l, bil (jT K 3) (α i) (β m) l
      = LocalAlgebraRank.Foundations.dot (v (σ1 i)) (β m) * w (σ1 i) l + LocalAlgebraRank.Foundations.dot (u (σ2 m)) (α i) * w (σ2 m) l := by
    intro i m l
    rw [hR1]
    have e : ∑ k, LocalAlgebraRank.Foundations.dot (u (σ1 k)) (α i) * LocalAlgebraRank.Foundations.dot (v (σ1 k)) (β m) * w (σ1 k) l
        = LocalAlgebraRank.Foundations.dot (v (σ1 i)) (β m) * w (σ1 i) l := by
      refine (sum_single i _ (fun k hk => by rw [hd1 k i, ite_eq_right hk, rzero_mul, rzero_mul])).trans ?_
      rw [hd1 i i, ite_eq_left rfl, CRing.one_mul]
    rw [e]
  have hR1b : ∀ m l, bil (jT K 3) p (β m) l = LocalAlgebraRank.Foundations.dot (u (σ2 m)) p * w (σ2 m) l := by
    intro m l
    rw [hR1, sum_eq_zero (fun k => by rw [hp0 k, rzero_mul, rzero_mul]), CRing.zero_add]
  have hβne : ∀ m, ¬ ∀ q, β m q = 0 := fun m h0 => by
    have h' := hd2 m m
    rw [ite_eq_left rfl, dot_zero_of h0] at h'
    exact Fld.one_ne_zero h'.symm
  have hpne : LocalAlgebraRank.Foundations.dot (ev q0) p ≠ 0 := by rw [hθp]; exact Fld.one_ne_zero
  have hc : ∀ m, LocalAlgebraRank.Foundations.dot (u (σ2 m)) p ≠ 0 := fun m h0 =>
    hβne m (injL H hpne (fun l => by rw [hR1b, h0, rzero_mul]))
  have hw2 : ∀ m l, w (σ2 m) l = FieldOps.inv (LocalAlgebraRank.Foundations.dot (u (σ2 m)) p) * bil (jT K 3) p (β m) l := fun m l => by
    rw [hR1b, ← CRing.mul_assoc, finv_mul (hc m), CRing.one_mul]

  have hm0 : ∃ m0, LocalAlgebraRank.Foundations.dot (ev q0) (β m0) ≠ 0 := by
    cases fin_or (fun m => fzero_em (LocalAlgebraRank.Foundations.dot (ev q0) (β m))) with
    | inr h => exact h
    | inl h =>
      exfalso
      have h1 : LocalAlgebraRank.Foundations.dot (ev q0) (ev q0) = ∑ l, LocalAlgebraRank.Foundations.dot (v (σ2 l)) (ev q0) * LocalAlgebraRank.Foundations.dot (ev q0) (β l) := by
        rw [dot_congr (fun _ => rfl) (hexp2 (ev q0)), dot_lin]
      rw [H.hθe, sum_eq_zero (fun l => by rw [h l, rmul_zero])] at h1
      exact Fld.one_ne_zero h1
  obtain ⟨m0, hm0⟩ := hm0
  obtain ⟨Y', hY'⟩ := H.hinv (β m0) hm0
  obtain ⟨P', hP'⟩ := H.hinv p hpne

  have hlam : ∀ i, LocalAlgebraRank.Foundations.dot (v (σ1 i)) (β m0) ≠ 0 := by
    intro i h0
    have h1 : ∀ l, bil (jT K 3) (fun q => α i q - (LocalAlgebraRank.Foundations.dot (u (σ2 m0)) (α i) * FieldOps.inv (LocalAlgebraRank.Foundations.dot (u (σ2 m0)) p)) * p q)
        (β m0) l = 0 := fun l => by
      rw [bil_sub_left, bil_smul_left, hR1a, h0, rzero_mul, CRing.zero_add, hw2, ← CRing.mul_assoc]
      exact rsub_self _
    have h2 := injR H hm0 h1
    have h3 : LocalAlgebraRank.Foundations.dot (u (σ2 m0)) (α i) * FieldOps.inv (LocalAlgebraRank.Foundations.dot (u (σ2 m0)) p) = 0 := by
      have h' := dot_zero_of (u := ev q0) h2
      rw [dot_sub_right, dot_smul_right, hθα i, hθp, rmul_one] at h'
      exact (req_of_sub_zero h').symm
    have h4 : ∀ q, α i q = 0 := fun q => by
      have h' := h2 q
      rw [h3, rzero_mul, CRing.sub_eq, rneg_zero, radd_zero] at h'
      exact h'
    have h' := hd1 i i
    rw [ite_eq_left rfl, dot_zero_of h4] at h'
    exact Fld.one_ne_zero h'.symm
  have hw1 : ∀ i l, w (σ1 i) l = FieldOps.inv (LocalAlgebraRank.Foundations.dot (v (σ1 i)) (β m0))
      * (bil (jT K 3) (α i) (β m0) l
        - LocalAlgebraRank.Foundations.dot (u (σ2 m0)) (α i) * FieldOps.inv (LocalAlgebraRank.Foundations.dot (u (σ2 m0)) p) * bil (jT K 3) p (β m0) l) := fun i l => by
    rw [hR1a, hw2]
    have e : FieldOps.inv (LocalAlgebraRank.Foundations.dot (v (σ1 i)) (β m0))
        * (LocalAlgebraRank.Foundations.dot (v (σ1 i)) (β m0) * w (σ1 i) l
          + LocalAlgebraRank.Foundations.dot (u (σ2 m0)) (α i) * (FieldOps.inv (LocalAlgebraRank.Foundations.dot (u (σ2 m0)) p) * bil (jT K 3) p (β m0) l)
          - LocalAlgebraRank.Foundations.dot (u (σ2 m0)) (α i) * FieldOps.inv (LocalAlgebraRank.Foundations.dot (u (σ2 m0)) p) * bil (jT K 3) p (β m0) l)
        = (FieldOps.inv (LocalAlgebraRank.Foundations.dot (v (σ1 i)) (β m0)) * LocalAlgebraRank.Foundations.dot (v (σ1 i)) (β m0)) * w (σ1 i) l := by ring
    rw [e, finv_mul (hlam i), CRing.one_mul]

  have hrel : ∀ i m l, bil (jT K 3) (α i) (β m) l
      = (LocalAlgebraRank.Foundations.dot (v (σ1 i)) (β m) * FieldOps.inv (LocalAlgebraRank.Foundations.dot (v (σ1 i)) (β m0))) * bil (jT K 3) (α i) (β m0) l
        + (-(LocalAlgebraRank.Foundations.dot (v (σ1 i)) (β m) * FieldOps.inv (LocalAlgebraRank.Foundations.dot (v (σ1 i)) (β m0))
            * (LocalAlgebraRank.Foundations.dot (u (σ2 m0)) (α i) * FieldOps.inv (LocalAlgebraRank.Foundations.dot (u (σ2 m0)) p)))) * bil (jT K 3) p (β m0) l
        + (LocalAlgebraRank.Foundations.dot (u (σ2 m)) (α i) * FieldOps.inv (LocalAlgebraRank.Foundations.dot (u (σ2 m)) p)) * bil (jT K 3) p (β m) l := by
    intro i m l
    rw [hR1a, hw1, hw2]
    ring

  have htr : ∀ i m l, bil (jT K 3) (bil (jT K 3) P' (α i)) (bil (jT K 3) Y' (β m)) l
      = (LocalAlgebraRank.Foundations.dot (v (σ1 i)) (β m) * FieldOps.inv (LocalAlgebraRank.Foundations.dot (v (σ1 i)) (β m0))) * bil (jT K 3) P' (α i) l
        + (-(LocalAlgebraRank.Foundations.dot (v (σ1 i)) (β m) * FieldOps.inv (LocalAlgebraRank.Foundations.dot (v (σ1 i)) (β m0))
            * (LocalAlgebraRank.Foundations.dot (u (σ2 m0)) (α i) * FieldOps.inv (LocalAlgebraRank.Foundations.dot (u (σ2 m0)) p)))) * ev q0 l
        + (LocalAlgebraRank.Foundations.dot (u (σ2 m)) (α i) * FieldOps.inv (LocalAlgebraRank.Foundations.dot (u (σ2 m)) p)) * bil (jT K 3) Y' (β m) l := by
    intro i m l
    rw [H.hA, bil_ext (jT K 3) (fun _ => rfl) (fun q => lcomm H (α i) Y' (β m) q) l,
      bil_ext (jT K 3) (fun _ => rfl) (fun q => bil_ext (jT K 3) (fun _ => rfl) (fun q' => hrel i m q') q) l,
      bil_ext (jT K 3) (fun _ => rfl) (fun q => bil_lin3_right (jT K 3) Y' _ _ _ _ _ _ q) l,
      bil_lin3_right]
    have e1 : ∀ q, bil (jT K 3) Y' (bil (jT K 3) (α i) (β m0)) q = α i q := fun q => by
      rw [bil_ext (jT K 3) (fun _ => rfl) (fun q' => H.hC (α i) (β m0) q') q, cancelL H hY']
    have e2 : ∀ q, bil (jT K 3) Y' (bil (jT K 3) p (β m0)) q = p q := fun q => by
      rw [bil_ext (jT K 3) (fun _ => rfl) (fun q' => H.hC p (β m0) q') q, cancelL H hY']
    have e3 : bil (jT K 3) P' (bil (jT K 3) Y' (bil (jT K 3) p (β m))) l = bil (jT K 3) Y' (β m) l := by
      rw [bil_ext (jT K 3) (fun _ => rfl) (fun q => lcomm H Y' p (β m) q) l, cancelL H hP']
    rw [bil_ext (jT K 3) (fun _ => rfl) e1 l, bil_ext (jT K 3) (fun _ => rfl) e2 l, e3, hP']

  have hΔ : ∀ i m, bil (jT K 3) P' (α i) q1 * bil (jT K 3) Y' (β m) q3
      = bil (jT K 3) P' (α i) q3 * bil (jT K 3) Y' (β m) q1 := by
    intro i m
    refine noM32 _ _ _ _ _ ?_ (htr i m)
    have h' := H.hθm P' (α i)
    rw [hθα i, rmul_zero, dot_ev_left] at h'
    exact h'

  have hspan : ∀ z : Fin 5 → K, z q0 = 0 → ∀ q, z q = ∑ i, LocalAlgebraRank.Foundations.dot (u (σ1 i)) (bil (jT K 3) p z) * bil (jT K 3) P' (α i) q := by
    intro z hz q
    have h0 : LocalAlgebraRank.Foundations.dot (ev q0) (bil (jT K 3) p z) = 0 := by
      rw [H.hθm, dot_ev_left z q0, hz, rmul_zero]
    rw [← cancelL H hP' z q, bil_ext (jT K 3) (fun _ => rfl) (hexp1 _ h0) q, bil_lin_right]
  have hv3 : ∀ m, bil (jT K 3) Y' (β m) q3 = 0 := by
    intro m
    have h' := delta_comb _ _ (ev q1) (bil (jT K 3) Y' (β m)) (hspan (ev q1) (ite_eq_right (by decide)))
      (fun i => hΔ i m)
    rw [show ev q1 q1 = (1 : K) from ite_eq_left rfl, show ev q1 q3 = (0 : K) from ite_eq_right (by decide),
      CRing.one_mul, rzero_mul, CRing.sub_eq, rneg_zero, radd_zero] at h'
    exact h'
  have hv1 : ∀ m, bil (jT K 3) Y' (β m) q1 = 0 := by
    intro m
    have h' := delta_comb _ _ (ev q3) (bil (jT K 3) Y' (β m)) (hspan (ev q3) (ite_eq_right (by decide)))
      (fun i => hΔ i m)
    rw [show ev q3 q1 = (0 : K) from ite_eq_right (by decide), show ev q3 q3 = (1 : K) from ite_eq_left rfl,
      rzero_mul, CRing.one_mul] at h'
    exact (req_of_sub_zero h').symm

  have hX : ev q1 q1 = ∑ m, LocalAlgebraRank.Foundations.dot (v (σ2 m)) (bil (jT K 3) (β m0) (ev q1)) * bil (jT K 3) Y' (β m) q1 := by
    rw [← cancelL H hY' (ev q1) q1, bil_ext (jT K 3) (fun _ => rfl) (hexp2 _) q1, bil_lin_right]
  rw [show ev q1 q1 = (1 : K) from ite_eq_left rfl, sum_eq_zero (fun m => by rw [hv1 m, rmul_zero])] at hX
  exact Fld.one_ne_zero hX

theorem j32_lower {r : Nat} (hr : LocalAlgebraRank.Foundations.BilinRankLE (bil (jT K 3)) r) : 10 ≤ r := by
  cases Nat.lt_or_ge r 10 with
  | inr h => exact h
  | inl h => exact absurd (rank_mono hr (Nat.le_of_lt_succ h)) j32_no9

end

end LocalAlgebraRank.Js2
