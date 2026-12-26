import LocalAlgebraRank.Foundations.Vec

/-!
# `LocalAlgebraRank.Foundations.LinAlg`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.Foundations

def bnat : Bool → Nat
  | true => 1
  | false => 0

def cnt : {r : Nat} → (Fin r → Bool) → Nat
  | 0, _ => 0
  | _+1, S => bnat (S fz) + cnt (fun t => S t.succ)

theorem cnt_succ {r : Nat} (S : Fin (r+1) → Bool) : cnt S = bnat (S fz) + cnt (fun t => S t.succ) := rfl

theorem bnat_le (b : Bool) : bnat b ≤ 1 := by cases b <;> decide

theorem cnt_le : ∀ {r : Nat} (S : Fin r → Bool), cnt S ≤ r
  | 0, _ => Nat.le_refl 0
  | r+1, S => by
    rw [cnt_succ, Nat.add_comm]
    exact Nat.add_le_add (cnt_le _) (bnat_le _)

theorem cnt_true : ∀ (r : Nat), cnt (fun _ : Fin r => true) = r
  | 0 => rfl
  | r+1 => by rw [cnt_succ, cnt_true r]; exact Nat.add_comm 1 r

theorem cnt_congr : ∀ {r : Nat} {S T : Fin r → Bool}, (∀ t, S t = T t) → cnt S = cnt T
  | 0, _, _, _ => rfl
  | r+1, S, T, h => by rw [cnt_succ, cnt_succ, h fz, cnt_congr (fun t => h t.succ)]

theorem cnt_mono : ∀ {r : Nat} {S T : Fin r → Bool}, (∀ t, S t = true → T t = true) → cnt S ≤ cnt T
  | 0, _, _, _ => Nat.le_refl 0
  | r+1, S, T, h => by
    rw [cnt_succ, cnt_succ]
    refine Nat.add_le_add ?_ (cnt_mono (fun t => h t.succ))
    cases e : S fz with
    | false => exact Nat.zero_le _
    | true => rw [h fz e]; exact Nat.le_refl 1

theorem cnt_avoid : ∀ {r k : Nat} (S : Fin r → Bool) (g : Fin k → Fin r),
    (∀ i j, g i = g j → i = j) → (∀ i, S (g i) = false) → cnt S + k ≤ r
  | 0, 0, _, _, _, _ => Nat.le_refl 0
  | 0, _+1, _, g, _, _ => (g fz).elim0
  | r+1, k, S, g, hg, hS => by
    cases fin_em' (fun i => g i = fz) with
    | inl h =>
      obtain ⟨i0, hi0⟩ := h
      cases k with
      | zero => exact i0.elim0
      | succ k =>
        have h1 : ∀ j : Fin k, ∃ t : Fin r, g (skip i0 j) = t.succ := by
          intro j
          cases fin_cases0 (g (skip i0 j)) with
          | inl e => exact absurd (hg _ _ (e.trans hi0.symm)) (skip_ne i0 j)
          | inr e => exact e
        obtain ⟨g', hg'⟩ := fin_choice h1
        have inj : ∀ i j, g' i = g' j → i = j := fun i j e =>
          skip_inj i0 (hg _ _ (by rw [hg' i, hg' j, e]))
        have ih := cnt_avoid (fun t => S t.succ) g' inj (fun j => by
          show S (g' j).succ = false
          rw [← hg' j]; exact hS _)
        rw [cnt_succ, ← hi0, hS i0]
        show 0 + cnt (fun t => S t.succ) + (k+1) ≤ r + 1
        rw [Nat.zero_add, ← Nat.add_assoc]
        exact Nat.succ_le_succ ih
    | inr h =>
      have h1 : ∀ i : Fin k, ∃ t : Fin r, g i = t.succ := by
        intro i
        cases fin_cases0 (g i) with
        | inl e => exact absurd e (h i)
        | inr e => exact e
      obtain ⟨g', hg'⟩ := fin_choice h1
      have inj : ∀ i j, g' i = g' j → i = j := fun i j e =>
        hg _ _ (by rw [hg' i, hg' j, e])
      have ih := cnt_avoid (fun t => S t.succ) g' inj (fun j => by
        show S (g' j).succ = false
        rw [← hg' j]; exact hS _)
      rw [cnt_succ, Nat.add_assoc, Nat.add_comm]
      exact Nat.add_le_add ih (bnat_le _)

theorem exists_outside {r k : Nat} (g : Fin k → Fin r) (hk : k < r) : ∃ t, ∀ i, g i ≠ t := by
  have h : ∀ t, (∃ i, ¬ (g i ≠ t)) ∨ (∀ i, g i ≠ t) := fun t =>
    (fin_em (fun i => g i ≠ t)).elim Or.inr Or.inl
  cases fin_or h with
  | inr h => exact h
  | inl h =>
    exfalso
    have h1 : ∀ t, ∃ i, g i = t := fun t => by
      obtain ⟨i, hi⟩ := h t
      exact ⟨i, Decidable.byContradiction hi⟩
    obtain ⟨ρ, hρ⟩ := fin_choice h1
    have := pigeon ρ (fun s t e => by rw [← hρ s, ← hρ t, e])
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hk this)

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [FieldOps F] [Fld F]

def kerP {n : Nat} (u : Fin (n+1) → F) (c : Fin (n+1)) : Fin (n+1) → Fin n → F :=
  fun i j => ev (skip c j) i - (u (skip c j) * FieldOps.inv (u c)) * ev c i

theorem kerP_col {n : Nat} {u : Fin (n+1) → F} {c : Fin (n+1)} (hc : u c ≠ 0) (j : Fin n) :
    ∑ i, u i * kerP u c i j = 0 := by
  have h : ∑ i, u i * kerP u c i j = dot u (fun i => ev (skip c j) i - (u (skip c j) * FieldOps.inv (u c)) * ev c i) := rfl
  rw [h, dot_sub_right, dot_smul_right, dot_ev, dot_ev, CRing.mul_assoc, finv_mul hc, rmul_one, rsub_self]

theorem kerP_dot {n : Nat} {u : Fin (n+1) → F} {c : Fin (n+1)} (hc : u c ≠ 0) (x' : Fin n → F) :
    dot u (mv (kerP u c) x') = 0 := by
  rw [dot_mv]
  exact dot_zero_of_left (fun j => kerP_col hc j)

theorem kerP_skip {n : Nat} (u : Fin (n+1) → F) (c : Fin (n+1)) (x' : Fin n → F) (j : Fin n) :
    mv (kerP u c) x' (skip c j) = x' j := by
  show ∑ j', kerP u c (skip c j) j' * x' j' = x' j
  refine (sum_congr (fun j' => ?_)).trans (sum_ite_eq' j x')
  show (ev (skip c j') (skip c j) - (u (skip c j') * FieldOps.inv (u c)) * ev c (skip c j)) * x' j' = _
  have h1 : ev c (skip c j) = (0 : F) := ite_eq_right (skip_ne c j)
  rw [h1, rmul_zero, CRing.sub_eq, rneg_zero, radd_zero]
  by_cases e : j = j'
  · rw [ite_eq_left e]
    have h2 : ev (skip c j') (skip c j) = (1 : F) := ite_eq_left (congrArg (skip c) e)
    rw [h2, CRing.one_mul]
  · rw [ite_eq_right e]
    have h2 : ev (skip c j') (skip c j) = (0 : F) := ite_eq_right (fun h => e (skip_inj c h))
    rw [h2, rzero_mul]

theorem kerP_inj {n : Nat} (u : Fin (n+1) → F) (c : Fin (n+1)) (x' : Fin n → F)
    (h : ∀ i, mv (kerP u c) x' i = 0) (j : Fin n) : x' j = 0 := by
  rw [← kerP_skip u c x' j]; exact h _

theorem kerP_ne {n : Nat} (u : Fin (n+1) → F) (c : Fin (n+1)) {x' : Fin n → F} {j : Fin n}
    (h : x' j ≠ 0) : mv (kerP u c) x' (skip c j) ≠ 0 := by
  rw [kerP_skip]; exact h

theorem kerP_surj {n : Nat} {u : Fin (n+1) → F} {c : Fin (n+1)} (hc : u c ≠ 0) {x : Fin (n+1) → F}
    (hx : dot u x = 0) (i : Fin (n+1)) : mv (kerP u c) (fun j => x (skip c j)) i = x i := by
  have hs : ∀ j, mv (kerP u c) (fun j => x (skip c j)) (skip c j) = x (skip c j) :=
    fun j => kerP_skip u c _ j
  have hcc : mv (kerP u c) (fun j => x (skip c j)) c = x c := by
    have hy : dot u (mv (kerP u c) (fun j => x (skip c j))) = 0 := kerP_dot hc _
    have hd : dot u (fun i => x i - mv (kerP u c) (fun j => x (skip c j)) i)
        = u c * (x c - mv (kerP u c) (fun j => x (skip c j)) c) := by
      unfold dot
      refine sum_single c _ (fun i hi => ?_)
      obtain ⟨j, rfl⟩ := skip_surj c i hi
      show u (skip c j) * (x (skip c j) - mv (kerP u c) (fun j => x (skip c j)) (skip c j)) = 0
      rw [hs j, rsub_self, rmul_zero]
    rw [dot_sub_right, hx, hy, rsub_self] at hd
    cases fmul_eq_zero hd.symm with
    | inl e => exact absurd e hc
    | inr e => exact (req_of_sub_zero e).symm
  by_cases e : i = c
  · rw [e]; exact hcc
  · obtain ⟨j, rfl⟩ := skip_surj c i e
    exact hs j

theorem exists_kernel_mask : ∀ {r m : Nat} (A : Fin r → Fin m → F) (S : Fin r → Bool), cnt S < m →
    ∃ y : Fin m → F, (∃ j, y j ≠ 0) ∧ ∀ t, S t = true → dot (A t) y = 0
  | 0, m, _, _, hm => by
    cases m with
    | zero => exact absurd hm (Nat.lt_irrefl 0)
    | succ m =>
      refine ⟨ev fz, ⟨fz, ?_⟩, fun t => t.elim0⟩
      show (if (fz : Fin (m+1)) = fz then (1 : F) else 0) ≠ 0
      rw [ite_eq_left rfl]; exact Fld.one_ne_zero
  | r+1, m, A, S, hm => by
    have rest : cnt (fun t => S t.succ) < m →
        (∀ y : Fin m → F, S fz = true → dot (A fz) y = 0) →
        ∃ y : Fin m → F, (∃ j, y j ≠ 0) ∧ ∀ t, S t = true → dot (A t) y = 0 := by
      intro h1 h2
      obtain ⟨y, hy, hy'⟩ := exists_kernel_mask (fun t => A t.succ) (fun t => S t.succ) h1
      refine ⟨y, hy, fun t ht => ?_⟩
      cases fin_cases0 t with
      | inl e => rw [e] at ht ⊢; exact h2 y ht
      | inr e => obtain ⟨t', rfl⟩ := e; exact hy' t' ht
    have hle : cnt (fun t => S t.succ) ≤ cnt S := by
      rw [cnt_succ]; exact Nat.le_add_left _ _
    cases e0 : S fz with
    | false =>
      exact rest (Nat.lt_of_le_of_lt hle hm) (fun _ h => absurd (e0.symm.trans h) Bool.false_ne_true)
    | true =>
      cases fin_em (fun j => A fz j = 0) with
      | inl hz =>
        exact rest (Nat.lt_of_le_of_lt hle hm) (fun y _ => dot_zero_of_left hz)
      | inr hz =>
        obtain ⟨c, hc⟩ := hz
        cases m with
        | zero => exact c.elim0
        | succ m =>
          have hm' : cnt (fun t => S t.succ) < m := by
            have h1 : cnt S = 1 + cnt (fun t => S t.succ) := by rw [cnt_succ, e0]; rfl
            rw [h1, Nat.add_comm] at hm
            exact Nat.lt_of_succ_lt_succ hm
          let P := kerP (A fz) c
          obtain ⟨y', ⟨j, hj⟩, hy'⟩ :=
            exists_kernel_mask (fun t => mvT P (A t.succ)) (fun t => S t.succ) hm'
          refine ⟨mv P y', ⟨skip c j, kerP_ne _ _ hj⟩, fun t ht => ?_⟩
          cases fin_cases0 t with
          | inl e => rw [e]; exact kerP_dot hc y'
          | inr e =>
            obtain ⟨t', rfl⟩ := e
            rw [dot_mv]; exact hy' t' ht

theorem exists_kernel {r m : Nat} (A : Fin r → Fin m → F) (h : r < m) :
    ∃ y : Fin m → F, (∃ j, y j ≠ 0) ∧ ∀ t, dot (A t) y = 0 := by
  obtain ⟨y, hy, hy'⟩ := exists_kernel_mask A (fun _ => true) (by rw [cnt_true]; exact h)
  exact ⟨y, hy, fun t => hy' t rfl⟩

theorem inj_count {r k p : Nat} (ℓ : Fin r → Fin k → F) (w : Fin r → Fin p → F) (S : Fin r → Bool)
    (hS : ∀ t, S t = false → ∀ α q, dot (ℓ t) α * w t q = 0)
    (hinj : ∀ α : Fin k → F, (∀ q, ∑ t, dot (ℓ t) α * w t q = 0) → ∀ j, α j = 0) :
    k ≤ cnt S := by
  cases Nat.lt_or_ge (cnt S) k with
  | inr h => exact h
  | inl h =>
    exfalso
    obtain ⟨α, ⟨j, hj⟩, hα⟩ := exists_kernel_mask ℓ S h
    apply hj
    refine hinj α (fun q => sum_eq_zero (fun t => ?_)) j
    cases e : S t with
    | true => rw [hα t e, rzero_mul]
    | false => exact hS t e α q

theorem info_set : ∀ {n r : Nat} (u : Fin r → Fin n → F),
    (∀ x : Fin n → F, (∀ t, dot (u t) x = 0) → ∀ i, x i = 0) →
    ∃ (σ : Fin n → Fin r) (a : Fin n → Fin n → F), (∀ k l, σ k = σ l → k = l) ∧
      ∀ k l, dot (u (σ k)) (a l) = if k = l then 1 else 0
  | 0, _, _, _ => ⟨fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩
  | n+1, r, u, hu => by

    have hex : ∃ t0 c, u t0 c ≠ 0 := by
      cases fin_or (fun t => fin_em (fun j => u t j = 0)) with
      | inr h => obtain ⟨t, j, hj⟩ := h; exact ⟨t, j, hj⟩
      | inl h =>
        exfalso
        have h1 := hu (ev fz) (fun t => dot_zero_of_left (h t)) fz
        have h2 : ev fz (fz : Fin (n+1)) = (1 : F) := ite_eq_left rfl
        exact Fld.one_ne_zero (h2.symm.trans h1)
    obtain ⟨t0, c, hc⟩ := hex
    let P := kerP (u t0) c
    have hu' : ∀ x' : Fin n → F, (∀ t, dot (mvT P (u t)) x' = 0) → ∀ j, x' j = 0 := by
      intro x' hx'
      apply kerP_inj (u t0) c x'
      apply hu
      intro t
      rw [dot_mv]; exact hx' t
    obtain ⟨σ', a', hσ', ha'⟩ := info_set (fun t => mvT P (u t)) hu'
    have hP0 : ∀ x', dot (u t0) (mv P x') = 0 := fun x' => kerP_dot hc x'
    have hne : ∀ k, σ' k ≠ t0 := by
      intro k e
      have h1 := ha' k k
      rw [ite_eq_left rfl, e, ← dot_mv, hP0] at h1
      exact Fld.one_ne_zero h1.symm

    let z : Fin (n+1) → F := fun i => FieldOps.inv (u t0 c) * ev c i
    let a0 : Fin (n+1) → F := fun i => z i - ∑ l, dot (u (σ' l)) z * mv P (a' l) i
    have hσ'P : ∀ k l, dot (u (σ' k)) (mv P (a' l)) = if k = l then 1 else 0 := by
      intro k l; rw [dot_mv]; exact ha' k l
    have hz : dot (u t0) z = 1 := by
      show dot (u t0) (fun i => FieldOps.inv (u t0 c) * ev c i) = 1
      rw [dot_smul_right, dot_ev, finv_mul hc]
    have ha0 : ∀ t, dot (u t) a0 = dot (u t) z - ∑ l, dot (u (σ' l)) z * dot (u t) (mv P (a' l)) := by
      intro t
      show dot (u t) (fun i => z i - ∑ l, dot (u (σ' l)) z * mv P (a' l) i) = _
      rw [dot_sub_right, dot_lin]
    refine ⟨fcons t0 σ', fcons a0 (fun l => mv P (a' l)), ?_, ?_⟩
    · intro k l e
      cases fin_cases0 k with
      | inl ek =>
        cases fin_cases0 l with
        | inl el => rw [ek, el]
        | inr el =>
          obtain ⟨l', rfl⟩ := el; rw [ek] at e
          exact absurd e.symm (hne l')
      | inr ek =>
        obtain ⟨k', rfl⟩ := ek
        cases fin_cases0 l with
        | inl el => rw [el] at e; exact absurd e (hne k')
        | inr el =>
          obtain ⟨l', rfl⟩ := el
          exact congrArg Fin.succ (hσ' k' l' e)
    · intro k l
      cases fin_cases0 k with
      | inl ek =>
        rw [ek]
        cases fin_cases0 l with
        | inl el =>
          rw [el, ite_eq_left rfl]
          show dot (u t0) a0 = 1
          rw [ha0, hz, sum_eq_zero (fun l => by rw [hP0, rmul_zero]), CRing.sub_eq, rneg_zero, radd_zero]
        | inr el =>
          obtain ⟨l', rfl⟩ := el
          rw [ite_eq_right (fz_ne_succ l')]
          exact hP0 (a' l')
      | inr ek =>
        obtain ⟨k', rfl⟩ := ek
        cases fin_cases0 l with
        | inl el =>
          rw [el, ite_eq_right (succ_ne_fz k')]
          show dot (u (σ' k')) a0 = 0
          rw [ha0]
          have h1 : ∑ l, dot (u (σ' l)) z * dot (u (σ' k')) (mv P (a' l)) = dot (u (σ' k')) z := by
            refine (sum_congr (fun l => ?_)).trans (sum_ite_eq' k' (fun l => dot (u (σ' l)) z))
            rw [hσ'P]
            by_cases e : k' = l
            · rw [ite_eq_left e, ite_eq_left e, rmul_one]
            · rw [ite_eq_right e, ite_eq_right e, rmul_zero]
          rw [h1, rsub_self]
        | inr el =>
          obtain ⟨l', rfl⟩ := el
          show dot (u (σ' k')) (mv P (a' l')) = _
          rw [hσ'P]
          by_cases e : k' = l'
          · rw [ite_eq_left e, ite_eq_left (congrArg Fin.succ e)]
          · rw [ite_eq_right e, ite_eq_right (succ_ne_succ e)]

end

end LocalAlgebraRank.Foundations
