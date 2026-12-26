import LocalAlgebraRank.TightPlusOne.Gen

/-!
# `LocalAlgebraRank.Js2.Core`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.Js2
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit LocalAlgebraRank.NilPeel LocalAlgebraRank.TightPlusOne

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [FieldOps F] [Fld F]

structure CAlg {N d : Nat} (T : Fin N → Fin N → Fin N → F) (e θ : Fin N → F) (E : Fin N → Fin d → F) : Prop where
  hA : Assoc T
  hC : ∀ x y k, bil T x y k = bil T y x k
  hU : UnitE T e
  hθe : dot θ e = 1
  hθm : ∀ x y, dot θ (bil T x y) = dot θ x * dot θ y
  hinv : ∀ x, dot θ x ≠ 0 → ∃ x', ∀ k, bil T x' x k = e k
  hEθ : ∀ z, dot θ (mv E z) = 0
  hEi : ∀ z, (∀ l, mv E z l = 0) → ∀ j, z j = 0
  hEs : ∀ x, dot θ x = 0 → ∃ z, ∀ l, x l = mv E z l

theorem bil_smul_right {n : Nat} (T : Fin n → Fin n → Fin n → F) (c : F) (x y : Fin n → F) (k : Fin n) :
    bil T x (fun j => c * y j) k = c * bil T x y k := by
  show ∑ i, ∑ j, x i * (c * y j) * T i j k = c * ∑ i, ∑ j, x i * y j * T i j k
  rw [← sum_mul_left]
  exact sum_congr (fun i => by rw [← sum_mul_left]; exact sum_congr (fun j => by ring))

theorem bil_smul_left {n : Nat} (T : Fin n → Fin n → Fin n → F) (c : F) (x y : Fin n → F) (k : Fin n) :
    bil T (fun j => c * x j) y k = c * bil T x y k := by
  show ∑ i, ∑ j, (c * x i) * y j * T i j k = c * ∑ i, ∑ j, x i * y j * T i j k
  rw [← sum_mul_left]
  exact sum_congr (fun i => by rw [← sum_mul_left]; exact sum_congr (fun j => by ring))

section alg
variable {N d : Nat} {T : Fin N → Fin N → Fin N → F} {e θ : Fin N → F} {E : Fin N → Fin d → F}

theorem lcomm (H : CAlg T e θ E) (a b c : Fin N → F) (k : Fin N) :
    bil T a (bil T b c) k = bil T b (bil T a c) k := by
  rw [← H.hA, bil_ext T (fun q => H.hC a b q) (fun _ => rfl) k, H.hA]

theorem cancelL (H : CAlg T e θ E) {a a' : Fin N → F} (ha : ∀ k, bil T a' a k = e k) (x : Fin N → F)
    (k : Fin N) : bil T a' (bil T a x) k = x k := by
  rw [← H.hA, bil_ext T ha (fun _ => rfl) k, H.hU.1]

theorem injL (H : CAlg T e θ E) {a : Fin N → F} (ha : dot θ a ≠ 0) {y : Fin N → F}
    (hy : ∀ k, bil T a y k = 0) : ∀ k, y k = 0 := by
  obtain ⟨a', ha'⟩ := H.hinv a ha
  intro k
  rw [← cancelL H ha' y k]
  exact bil_zero_right T a' hy k

theorem injR (H : CAlg T e θ E) {a : Fin N → F} (ha : dot θ a ≠ 0) {y : Fin N → F}
    (hy : ∀ k, bil T y a k = 0) : ∀ k, y k = 0 :=
  injL H ha (fun k => (H.hC a y k).trans (hy k))

theorem ne_zero_of_theta {x : Fin N → F} (hx : dot θ x ≠ 0) (h0 : ∀ k, x k = 0) : False :=
  hx (dot_zero_of h0)

theorem core_sel (H : CAlg T e θ E) {r : Nat} {u v w : Fin r → Fin N → F} (hd : Decomp (bil T) u v w) :
    ∃ (σ1 : Fin d → Fin r) (α : Fin d → Fin N → F) (p : Fin N → F) (σ2 : Fin N → Fin r)
      (β : Fin N → Fin N → F),
      (∀ k l, σ1 k = σ1 l → k = l) ∧
      (∀ k l, dot (u (σ1 k)) (α l) = if k = l then 1 else 0) ∧
      (∀ l, dot θ (α l) = 0) ∧
      (∀ x, dot θ x = 0 → ∀ q, x q = ∑ k, dot (u (σ1 k)) x * α k q) ∧
      (∀ k, dot (u (σ1 k)) p = 0) ∧ dot θ p = 1 ∧
      (∀ k l, σ2 k = σ2 l → k = l) ∧ (∀ k, img σ1 (σ2 k) = false) ∧
      (∀ k l, dot (v (σ2 k)) (β l) = if k = l then 1 else 0) ∧
      (∀ x q, x q = ∑ l, dot (v (σ2 l)) x * β l q) := by

  obtain ⟨σ1, a1, hσ1, -, hd1, hker1⟩ := sel_basis E H.hEi u (fun _ => true) (fun z hz l => by
    rw [← H.hU.2 (mv E z) l, hd]
    exact sum_eq_zero (fun s => by rw [hz s rfl, rzero_mul, rzero_mul]))
  have hexp1 : ∀ x, dot θ x = 0 → ∀ q, x q = ∑ k, dot (u (σ1 k)) x * mv E (a1 k) q := by
    intro x hx q
    obtain ⟨z, hz⟩ := H.hEs x hx
    have hzz : ∀ j, z j = ∑ k, dot (u (σ1 k)) x * a1 k j := by
      have h0 := hker1 (fun j => z j - ∑ k, dot (u (σ1 k)) x * a1 k j) (fun k => by
        rw [dot_congr (fun _ => rfl) (mv_sub E z _), dot_sub_right,
          corr_dual' E (fun k => u (σ1 k)) a1 hd1 x k,
          ← dot_congr (fun _ => rfl) hz, rsub_self])
      exact fun j => req_of_sub_zero (h0 j)
    rw [hz q, mv_congr E hzz q, mv_lin]

  let α : Fin d → Fin N → F := fun l => mv E (a1 l)
  let p : Fin N → F := mv (projD (fun k => u (σ1 k)) α) e
  have hp0 : ∀ k, dot (u (σ1 k)) p = 0 := fun k => projD_dual (fun k => u (σ1 k)) α hd1 e k
  have hθp : dot θ p = 1 :=
    (projD_ker (fun k => u (σ1 k)) α θ (fun l => H.hEθ (a1 l)) e).trans H.hθe
  have hpne : dot θ p ≠ 0 := by rw [hθp]; exact Fld.one_ne_zero

  obtain ⟨σ2, b2, hσ2, hM2, hd2, hker2⟩ := sel_basis (idM N)
    (fun z hz j => by rw [← mv_id z j]; exact hz j) v (fun t => !img σ1 t) (fun z hz => by
      apply injL H hpne
      intro l
      rw [hd]
      refine sum_eq_zero (fun t => ?_)
      cases e1 : img σ1 t with
      | true =>
        obtain ⟨k, hk⟩ := img_true e1
        rw [← hk, hp0 k, rzero_mul, rzero_mul]
      | false => rw [hz t (by rw [e1]; rfl), rmul_zero, rzero_mul])
  have hexp2 : ∀ x q, x q = ∑ l, dot (v (σ2 l)) x * mv (idM N) (b2 l) q := by
    intro x q
    have h0 := hker2 (fun j => x j - ∑ l, dot (v (σ2 l)) x * b2 l j) (fun k => by
      rw [dot_congr (fun _ => rfl) (mv_sub (idM N) x _), dot_sub_right,
        corr_dual' (idM N) (fun k => v (σ2 k)) b2 hd2 x k,
        dot_congr (fun _ => rfl) (mv_id x), rsub_self])
    refine (req_of_sub_zero (h0 q)).trans (sum_congr (fun l => ?_))
    rw [mv_id]
  refine ⟨σ1, α, p, σ2, fun l => mv (idM N) (b2 l), hσ1, hd1, fun l => H.hEθ (a1 l), hexp1, hp0, hθp,
    hσ2, fun k => ?_, hd2, hexp2⟩
  have h := hM2 k
  cases e1 : img σ1 (σ2 k) with
  | false => rfl
  | true => rw [e1] at h; exact Bool.noConfusion h

end alg

end

end LocalAlgebraRank.Js2
