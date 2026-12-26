import LocalAlgebraRank.MatrixKit.Mat

/-!
# `LocalAlgebraRank.MatrixKit.Tools`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.MatrixKit
open LocalAlgebraRank.Foundations

def anyF : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => false
  | k+1, p => p fz || anyF k (fun i => p i.succ)

theorem anyF_true : ∀ {k : Nat} {p : Fin k → Bool}, anyF k p = true → ∃ i, p i = true
  | 0, _, h => Bool.noConfusion h
  | k+1, p, h => by
    have h' : (p fz || anyF k (fun i => p i.succ)) = true := h
    cases e : p fz with
    | true => exact ⟨fz, e⟩
    | false =>
      rw [e] at h'
      obtain ⟨i, hi⟩ := anyF_true (show anyF k (fun i => p i.succ) = true from h')
      exact ⟨i.succ, hi⟩

theorem anyF_of : ∀ {k : Nat} {p : Fin k → Bool} (i : Fin k), p i = true → anyF k p = true
  | 0, _, i, _ => i.elim0
  | k+1, p, i, h => by
    show (p fz || anyF k (fun i => p i.succ)) = true
    cases fin_cases0 i with
    | inl e => rw [e] at h; rw [h]; rfl
    | inr e =>
      obtain ⟨j, e⟩ := e
      rw [e] at h
      rw [anyF_of (p := fun i => p i.succ) j h]
      cases p fz <;> rfl

theorem nbeq_refl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n+1 => nbeq_refl n

def img {k r : Nat} (σ : Fin k → Fin r) (t : Fin r) : Bool := anyF k (fun i => Nat.beq (σ i).val t.val)

theorem img_true {k r : Nat} {σ : Fin k → Fin r} {t : Fin r} (h : img σ t = true) : ∃ i, σ i = t := by
  obtain ⟨i, hi⟩ := anyF_true h
  exact ⟨i, Fin.ext (Nat.eq_of_beq_eq_true hi)⟩

theorem img_of {k r : Nat} (σ : Fin k → Fin r) (i : Fin k) : img σ (σ i) = true :=
  anyF_of i (nbeq_refl _)

theorem img_false {k r : Nat} {σ : Fin k → Fin r} {t : Fin r} (h : img σ t = false) (i : Fin k) :
    σ i ≠ t := by
  intro e
  have h1 := img_of σ i
  rw [e, h] at h1
  exact Bool.noConfusion h1

theorem bnot_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact Bool.noConfusion h

theorem band_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact ⟨rfl, h⟩

theorem band_mk {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

theorem bnot_of_false {b : Bool} (h : b = false) : (!b) = true := by
  rw [h]; rfl

theorem bor_split {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

theorem cnt_compl : ∀ {r : Nat} (S : Fin r → Bool), cnt S + cnt (fun t => !S t) = r
  | 0, _ => rfl
  | r+1, S => by
    have ih := cnt_compl (fun t => S t.succ)
    have key : ∀ (b : Bool) (A B : Nat), A + B = r → bnat b + A + (bnat (!b) + B) = r + 1 := by
      intro b A B h
      rw [← h]
      cases b with
      | true => show 1 + A + (0 + B) = A + B + 1; nring [A, B]
      | false => show 0 + A + (1 + B) = A + B + 1; nring [A, B]
    exact key (S fz) _ _ ih

theorem cnt_ge_of_inj {k r : Nat} (S : Fin r → Bool) (g : Fin k → Fin r)
    (hg : ∀ i j, g i = g j → i = j) (hS : ∀ i, S (g i) = true) : k ≤ cnt S := by
  have h1 : cnt (fun t => !S t) + k ≤ r :=
    cnt_avoid (fun t => !S t) g hg (fun i => by show (!S (g i)) = false; rw [hS i]; rfl)
  have h2 : r = cnt S + cnt (fun t => !S t) := (cnt_compl S).symm
  lin [cnt S, cnt (fun t => !S t), k, r] using h1, h2

theorem cnt_or_disj : ∀ {r : Nat} (S T : Fin r → Bool), (∀ t, S t = true → T t = false) →
    cnt (fun t => S t || T t) = cnt S + cnt T
  | 0, _, _, _ => rfl
  | r+1, S, T, h => by
    have ih := cnt_or_disj (fun t => S t.succ) (fun t => T t.succ) (fun t => h t.succ)
    have key : ∀ (a b : Bool) (A B C : Nat), (a = true → b = false) → C = A + B →
        bnat (a || b) + C = bnat a + A + (bnat b + B) := by
      intro a b A B C hab hC
      rw [hC]
      cases a with
      | true => rw [hab rfl]; show 1 + (A + B) = 1 + A + (0 + B); nring [A, B]
      | false => show bnat b + (A + B) = 0 + A + (bnat b + B); nring [bnat b, A, B]
    exact key (S fz) (T fz) _ _ _ (h fz) ih

theorem cnt_three {r : Nat} (S T U : Fin r → Bool) (h1 : ∀ t, S t = true → T t = false)
    (h2 : ∀ t, S t = true → U t = false) (h3 : ∀ t, T t = true → U t = false) :
    cnt S + cnt T + cnt U ≤ r := by
  have e1 := cnt_or_disj S T h1
  have e2 := cnt_or_disj (fun t => S t || T t) U (fun t ht => by
    cases bor_split ht with
    | inl h => exact h2 t h
    | inr h => exact h3 t h)
  rw [← e1, ← e2]
  exact cnt_le _

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [FieldOps F] [Fld F]

theorem ker_param : ∀ {c d : Nat} (π : Fin c → Fin (d + c) → F),
    (∀ w : Fin c → F, ∃ x, ∀ i, dot (π i) x = w i) →
    ∃ E : Fin (d + c) → Fin d → F,
      (∀ z i, dot (π i) (mv E z) = 0) ∧
      (∀ z, (∀ l, mv E z l = 0) → ∀ j, z j = 0) ∧
      (∀ x, (∀ i, dot (π i) x = 0) → ∃ z, ∀ l, x l = mv E z l)
  | 0, d, _, _ =>
    ⟨idM d, fun _ i => i.elim0, fun z hz j => by rw [← mv_id z j]; exact hz j,
      fun x _ => ⟨x, fun l => (mv_id x l).symm⟩⟩
  | c+1, d, π, hs => by
    obtain ⟨x1, hx1⟩ := hs (fcons 1 (fun _ => 0))
    have hne : ∃ c', π fz c' ≠ 0 := by
      cases fin_em (fun a => π fz a = 0) with
      | inr h => exact h
      | inl h =>
        exfalso
        have h1 : dot (π fz) x1 = 1 := hx1 fz
        rw [dot_zero_of_left h] at h1
        exact Fld.one_ne_zero h1.symm
    obtain ⟨c', hc'⟩ := hne
    have hs' : ∀ w : Fin c → F, ∃ x, ∀ i, dot (mvT (kerP (π fz) c') (π (Fin.succ i))) x = w i := by
      intro w
      obtain ⟨x, hx⟩ := hs (fcons 0 w)
      have hx0 : dot (π fz) x = 0 := hx fz
      refine ⟨fun j => x (skip c' j), fun i => ?_⟩
      rw [← dot_mv]
      exact (dot_congr (fun _ => rfl) (fun l => kerP_surj hc' hx0 l)).trans (hx i.succ)
    obtain ⟨E', h1, h2, h3⟩ := ker_param (fun i => mvT (kerP (π fz) c') (π (Fin.succ i))) hs'
    refine ⟨mm (kerP (π fz) c') E', ?_, ?_, ?_⟩
    · intro z i
      have e : dot (π i) (mv (mm (kerP (π fz) c') E') z) = dot (π i) (mv (kerP (π fz) c') (mv E' z)) :=
        dot_congr (fun _ => rfl) (fun l => mv_mm (kerP (π fz) c') E' z l)
      rw [e]
      cases fin_cases0 i with
      | inl ei => rw [ei]; exact kerP_dot hc' _
      | inr ei =>
        obtain ⟨i', ei⟩ := ei
        rw [ei, dot_mv]; exact h1 z i'
    · intro z hz
      apply h2
      apply kerP_inj (π fz) c'
      intro l
      rw [← mv_mm]; exact hz l
    · intro x hx
      have hx0 : dot (π fz) x = 0 := hx fz
      have hx' : ∀ i, dot (mvT (kerP (π fz) c') (π (Fin.succ i))) (fun j => x (skip c' j)) = 0 := by
        intro i
        rw [← dot_mv]
        exact (dot_congr (fun _ => rfl) (fun l => kerP_surj hc' hx0 l)).trans (hx i.succ)
      obtain ⟨z, hz⟩ := h3 _ hx'
      refine ⟨z, fun l => ?_⟩
      rw [mv_mm, ← mv_congr (kerP (π fz) c') hz l]
      exact (kerP_surj hc' hx0 l).symm

theorem dual_inj {d r : Nat} (u : Fin r → Fin d → F) (σ : Fin d → Fin r) (a : Fin d → Fin d → F)
    (ha : ∀ k l, dot (u (σ k)) (a l) = if k = l then 1 else 0)
    (z : Fin d → F) (hz : ∀ k, dot (u (σ k)) z = 0) : ∀ j, z j = 0 := by
  obtain ⟨y, ⟨j0, hj0⟩, hy⟩ :=
    exists_kernel (fun i : Fin d => fcons (z i) (fun l => a l i)) (Nat.lt_succ_self d)
  have hrel : ∀ i, y fz * z i + ∑ l, y (Fin.succ l) * a l i = 0 := by
    intro i
    have h : z i * y fz + ∑ l, a l i * y (Fin.succ l) = 0 := hy i
    rw [CRing.mul_comm (y fz), sum_congr (fun l => CRing.mul_comm (y (Fin.succ l)) (a l i))]
    exact h
  have hk : ∀ k, y (Fin.succ k) = 0 := by
    intro k
    have h1 : dot (u (σ k)) (fun i => y fz * z i + ∑ l, y (Fin.succ l) * a l i) = 0 :=
      dot_zero_of (fun i => hrel i)
    rw [dot_add_right, dot_smul_right, hz k, rmul_zero, CRing.zero_add, dot_lin] at h1
    have h2 : ∑ l, y (Fin.succ l) * dot (u (σ k)) (a l) = y (Fin.succ k) := by
      refine (sum_congr (fun l => ?_)).trans (sum_delta_r (fun l => y (Fin.succ l)) k)
      rw [ha k l]
    exact h2.symm.trans h1
  have hy0 : y fz ≠ 0 := by
    intro e
    cases fin_cases0 j0 with
    | inl ej => rw [ej] at hj0; exact hj0 e
    | inr ej => obtain ⟨k, ek⟩ := ej; rw [ek] at hj0; exact hj0 (hk k)
  intro j
  have h := hrel j
  rw [sum_eq_zero (fun l => by rw [hk l, rzero_mul]), radd_zero] at h
  cases fmul_eq_zero h with
  | inl e => exact absurd e hy0
  | inr e => exact e

def msk (b : Bool) (x : F) : F :=
  match b with
  | true => x
  | false => 0

theorem rel_info {c d r : Nat} (π : Fin c → Fin (d + c) → F)
    (hπ : ∀ w : Fin c → F, ∃ x, ∀ i, dot (π i) x = w i)
    (u : Fin r → Fin (d + c) → F) (M : Fin r → Bool)
    (h0 : ∀ x, (∀ i, dot (π i) x = 0) → (∀ t, M t = true → dot (u t) x = 0) → ∀ l, x l = 0) :
    ∃ (σ : Fin d → Fin r) (a : Fin d → Fin (d + c) → F),
      (∀ k l, σ k = σ l → k = l) ∧ (∀ k, M (σ k) = true) ∧ (∀ l i, dot (π i) (a l) = 0) ∧
      (∀ k l, dot (u (σ k)) (a l) = if k = l then 1 else 0) ∧
      (∀ x, (∀ i, dot (π i) x = 0) → (∀ k, dot (u (σ k)) x = 0) → ∀ l, x l = 0) := by
  obtain ⟨E, hE1, hE2, hE3⟩ := ker_param π hπ
  have hu' : ∀ z : Fin d → F,
      (∀ t, dot ((fun t j => msk (M t) (mvT E (u t) j)) t) z = 0) → ∀ j, z j = 0 := by
    intro z hz
    apply hE2
    apply h0 _ (hE1 z)
    intro t ht
    have h : dot (fun j => msk (M t) (mvT E (u t) j)) z = 0 := hz t
    rw [ht] at h
    rw [dot_mv]; exact h
  obtain ⟨σ, a', hσ, ha'⟩ := info_set (fun t j => msk (M t) (mvT E (u t) j)) hu'
  have hM : ∀ k, M (σ k) = true := by
    intro k
    cases e : M (σ k) with
    | true => rfl
    | false =>
      exfalso
      have h : dot (fun j => msk (M (σ k)) (mvT E (u (σ k)) j)) (a' k) = if k = k then 1 else 0 :=
        ha' k k
      rw [ite_eq_left rfl, e] at h
      exact Fld.one_ne_zero (h.symm.trans (dot_zero_left _))
  have hdot : ∀ k (z : Fin d → F),
      dot (u (σ k)) (mv E z) = dot (fun j => msk (M (σ k)) (mvT E (u (σ k)) j)) z := by
    intro k z
    rw [dot_mv, hM k]; rfl
  refine ⟨σ, fun l => mv E (a' l), hσ, hM, fun l i => hE1 _ i, fun k l => ?_, fun x hx hk => ?_⟩
  · exact (hdot k (a' l)).trans (ha' k l)
  · obtain ⟨z, hz⟩ := hE3 x hx
    have hz0 : ∀ j, z j = 0 :=
      dual_inj (fun t j => msk (M t) (mvT E (u t) j)) σ a' ha' z (fun k =>
        (hdot k z).symm.trans ((dot_congr (fun _ => rfl) hz).symm.trans (hk k)))
    intro l
    rw [hz l]; exact dot_zero_of hz0

end

end LocalAlgebraRank.MatrixKit
