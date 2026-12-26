import LocalAlgebraRank.J4k.Lower

/-!
# `LocalAlgebraRank.J4k.Kit`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.J4k
open LocalAlgebraRank.Foundations

theorem fin_succ_all {n : Nat} {P : Fin (n+1) → Prop} (h0 : P fz) (hs : ∀ j : Fin n, P j.succ) : ∀ l, P l := by
  intro l
  cases fin_cases0 l with
  | inl e => rw [e]; exact h0
  | inr e => obtain ⟨j, e⟩ := e; rw [e]; exact hs j

theorem fin7_all {P : Fin 7 → Prop} (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩)
    (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩) (h6 : P ⟨6, by decide⟩) : ∀ l, P l :=
  fin_succ_all h0 (fin_succ_all h1 (fin_succ_all h2 (fin_succ_all h3 (fin_succ_all h4 (fin_succ_all h5
    (fin_succ_all h6 (fun j => j.elim0)))))))

theorem fin8_all {P : Fin 8 → Prop} (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩)
    (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩) (h6 : P ⟨6, by decide⟩)
    (h7 : P ⟨7, by decide⟩) : ∀ l, P l :=
  fin_succ_all h0 (fin_succ_all h1 (fin_succ_all h2 (fin_succ_all h3 (fin_succ_all h4 (fin_succ_all h5
    (fin_succ_all h6 (fin_succ_all h7 (fun j => j.elim0))))))))

section
variable {K : Type} [LocalAlgebraRank.Js2.Field' K]

def InSp {q n : Nat} (U : Fin q → Fin n → K) (v : Fin n → K) : Prop :=
  ∃ c : Fin q → K, ∀ l, v l = ∑ i, c i * U i l

theorem insp_basis {q n : Nat} (U : Fin q → Fin n → K) (i : Fin q) : InSp U (U i) :=
  ⟨ev i, fun l => (dot_ev_left (fun i' => U i' l) i).symm⟩

theorem insp_zero {q n : Nat} (U : Fin q → Fin n → K) : InSp U (fun _ => 0) :=
  ⟨fun _ => 0, fun _ => (sum_eq_zero (fun _ => rzero_mul _)).symm⟩

theorem insp_congr {q n : Nat} {U : Fin q → Fin n → K} {z z' : Fin n → K} (e : ∀ l, z l = z' l)
    (h : InSp U z') : InSp U z := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun l => (e l).trans (hc l)⟩

theorem insp_add_smul {q n : Nat} {U : Fin q → Fin n → K} {z w : Fin n → K} (c : K)
    (hz : InSp U z) (hw : InSp U w) : InSp U (fun l => z l + c * w l) := by
  obtain ⟨a, ha⟩ := hz
  obtain ⟨b, hb⟩ := hw
  refine ⟨fun i => a i + c * b i, fun l => ?_⟩
  show z l + c * w l = ∑ i, (a i + c * b i) * U i l
  rw [ha l, hb l, ← sum_mul_left, ← sum_add]
  exact sum_congr (fun i => by ring)

theorem insp_unscale {q n : Nat} {U : Fin q → Fin n → K} {z : Fin n → K} {d : K} (hd : d ≠ 0)
    (h : InSp U (fun l => d * z l)) : InSp U z := by
  obtain ⟨a, ha⟩ := h
  refine ⟨fun i => FieldOps.inv d * a i, fun l => ?_⟩
  have e : z l = FieldOps.inv d * (d * z l) := by
    rw [← CRing.mul_assoc, finv_mul hd, CRing.one_mul]
  rw [e, show d * z l = ∑ i, a i * U i l from ha l, ← sum_mul_left]
  exact sum_congr (fun i => (CRing.mul_assoc _ _ _).symm)

theorem insp6 {q n : Nat} {U : Fin q → Fin n → K} {w1 w2 w3 w4 w5 w6 z : Fin n → K}
    (h1 : InSp U w1) (h2 : InSp U w2) (h3 : InSp U w3) (h4 : InSp U w4) (h5 : InSp U w5) (h6 : InSp U w6)
    {d : K} (c1 c2 c3 c4 c5 c6 : K) (hd : d ≠ 0)
    (h : ∀ l, d * z l = c1 * w1 l + c2 * w2 l + c3 * w3 l + c4 * w4 l + c5 * w5 l + c6 * w6 l) :
    InSp U z := by
  have s0 := insp_zero U
  have s1 := insp_add_smul c1 s0 h1
  have s2 := insp_add_smul c2 s1 h2
  have s3 := insp_add_smul c3 s2 h3
  have s4 := insp_add_smul c4 s3 h4
  have s5 := insp_add_smul c5 s4 h5
  have s6 := insp_add_smul c6 s5 h6
  refine insp_unscale hd (insp_congr (fun l => ?_) s6)
  show d * z l = 0 + c1 * w1 l + c2 * w2 l + c3 * w3 l + c4 * w4 l + c5 * w5 l + c6 * w6 l
  rw [h l, CRing.zero_add]

theorem incl_of_scaled {n : Nat} {T : Fin n → Fin n → Fin n → K} {M : (Fin n → K) → (Fin n → K) → Fin n → K}
    (hM : ∀ x y l, bil T x y l = M x y l) {u v z1 z2 : Fin n → K} {d a b : K} (hd : d ≠ 0)
    (h : ∀ l, d * M u v l = a * z1 l + b * z2 l) :
    ∃ ab : K × K, ∀ l, bil T u v l = ab.1 * z1 l + ab.2 * z2 l := by
  refine ⟨(FieldOps.inv d * a, FieldOps.inv d * b), fun l => ?_⟩
  show bil T u v l = FieldOps.inv d * a * z1 l + FieldOps.inv d * b * z2 l
  rw [hM u v l]
  have e : M u v l = FieldOps.inv d * (d * M u v l) := by
    rw [← CRing.mul_assoc, finv_mul hd, CRing.one_mul]
  rw [e, h l]
  ring

theorem dot_lin_left {n m : Nat} (c : Fin m → K) (B : Fin n → Fin m → K) (y : Fin n → K) :
    dot (fun k => ∑ j, c j * B k j) y = ∑ j, c j * dot (fun k => B k j) y := by
  rw [dot_comm, dot_lin y c (fun j k => B k j)]
  exact sum_congr (fun j => by rw [dot_comm])

theorem expand_of_span {n : Nat} {U : Fin n → Fin n → K} {A : Fin n → Fin n → K}
    (hA : ∀ k l, ev k l = ∑ i, A k i * U i l) (x : Fin n → K) (l : Fin n) :
    x l = ∑ i, dot (fun k => A k i) x * U i l := by
  rw [ev_expand x l]
  have e1 : ∀ k, x k * ev k l = ∑ i, x k * A k i * U i l := fun k => by
    rw [hA k l, ← sum_mul_left]; exact sum_congr (fun i => (CRing.mul_assoc _ _ _).symm)
  rw [sum_congr e1, sum_comm]
  refine sum_congr (fun i => ?_)
  show ∑ k, x k * A k i * U i l = (∑ k, A k i * x k) * U i l
  rw [← sum_mul_right]
  exact sum_congr (fun k => by rw [CRing.mul_comm (x k) (A k i)])

theorem config_rank {n : Nat} (T : Fin n → Fin n → Fin n → K) (U V Z1 Z2 : Fin n → Fin n → K)
    (hU : ∀ k, InSp U (ev k)) (hV : ∀ k, InSp V (ev k))
    (hR : ∀ i j, ∃ ab : K × K, ∀ l, bil T (U i) (V j) l = ab.1 * Z1 i l + ab.2 * Z2 j l) :
    LocalAlgebraRank.Foundations.BilinRankLE (bil T) (n + n) := by
  obtain ⟨A, hA⟩ := fin_choice hU
  obtain ⟨B, hB⟩ := fin_choice hV
  obtain ⟨ab, hab⟩ := fin_choice (fun i => fin_choice (hR i))

  let uA : Fin n → Fin n → K := fun i k => A k i
  let vB : Fin n → Fin n → K := fun j k => B k j
  let v1 : Fin n → Fin n → K := fun i k => ∑ j, (ab i j).1 * vB j k
  let u2 : Fin n → Fin n → K := fun j k => ∑ i, (ab i j).2 * uA i k
  refine LocalAlgebraRank.ReindexKit.rank_add (f := fun x y l => ∑ i, dot (uA i) x * dot (v1 i) y * Z1 i l)
    (g := fun x y l => ∑ j, dot (u2 j) x * dot (vB j) y * Z2 j l)
    ⟨uA, v1, Z1, fun _ _ _ => rfl⟩ ⟨u2, vB, Z2, fun _ _ _ => rfl⟩ (fun x y l => ?_)
  have hx : ∀ l', x l' = ∑ i, dot (uA i) x * U i l' := expand_of_span hA x
  have hy : ∀ l', y l' = ∑ j, dot (vB j) y * V j l' := expand_of_span hB y
  rw [bil_ext T hx hy l, bil_lin_left]
  have e1 : ∀ i, dot (uA i) x * bil T (U i) (fun l' => ∑ j, dot (vB j) y * V j l') l
      = dot (uA i) x * dot (v1 i) y * Z1 i l + ∑ j, (dot (uA i) x * (ab i j).2 * dot (vB j) y) * Z2 j l := by
    intro i
    rw [bil_lin_right]
    have e2 : ∀ j, dot (vB j) y * bil T (U i) (V j) l
        = (ab i j).1 * dot (vB j) y * Z1 i l + (ab i j).2 * dot (vB j) y * Z2 j l := fun j => by
      rw [hab i j l]; ring
    rw [sum_congr e2, sum_add]
    have e3 : dot (v1 i) y = ∑ j, (ab i j).1 * dot (vB j) y := dot_lin_left _ _ y
    rw [e3]
    have h1 : ∑ j, (ab i j).1 * dot (vB j) y * Z1 i l = (∑ j, (ab i j).1 * dot (vB j) y) * Z1 i l :=
      sum_mul_right _ _
    have h2 : dot (uA i) x * ∑ j, (ab i j).2 * dot (vB j) y * Z2 j l
        = ∑ j, dot (uA i) x * (ab i j).2 * dot (vB j) y * Z2 j l := by
      rw [← sum_mul_left]; exact sum_congr (fun j => by ring)
    rw [h1, rmul_add, h2, CRing.mul_assoc]
  rw [sum_congr e1, sum_add]
  refine congrArg (fun t => (∑ i, dot (uA i) x * dot (v1 i) y * Z1 i l) + t) ?_
  rw [sum_comm]
  refine sum_congr (fun j => ?_)
  have e6 : dot (u2 j) x = ∑ i, (ab i j).2 * dot (uA i) x := dot_lin_left _ _ x
  rw [e6, ← sum_mul_right, ← sum_mul_right]
  exact sum_congr (fun i => by ring)

theorem one_ne' : (1 : K) ≠ 0 := Fld.one_ne_zero

theorem ne_zero_of_eq {a b : K} (e : a = b) (hb : b ≠ 0) : a ≠ 0 := fun h => hb (e.symm.trans h)

theorem qne {N : Nat} {q : Fin N → K} (hq : ∀ i j, q i = q j → i = j) (a b : Fin N)
    (h : Nat.beq a.val b.val = false) : q a ≠ q b := fun e => by
  have e2 : a.val = b.val := congrArg Fin.val (hq a b e)
  rw [e2, LocalAlgebraRank.Js2.nbeq_self] at h
  exact Bool.noConfusion h

end

end LocalAlgebraRank.J4k
