import LocalAlgebraRank.CyclicKit.Poly

/-!
# `LocalAlgebraRank.CyclicKit.Cyc`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.CyclicKit
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit LocalAlgebraRank.PencilKit

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [FieldOps F] [Fld F]

structure RatCan {n : Nat} (M : Fin n → Fin n → F) (k : Nat) (g : Fin k → Fin n → F) (d : Fin k → Nat)
    (f : Fin k → List F) : Prop where
  deg : ∀ j, DegLT (f j) (d j + 1)
  mon : ∀ j, coef (f j) (d j) = 1
  ann : ∀ j i, pv M (f j) (g j) i = 0
  ind : ∀ p : Fin k → List F, (∀ j, DegLT (p j) (d j)) → (∀ i, ∑ j, pv M (p j) (g j) i = 0) →
    ∀ j l, coef (p j) l = 0
  span : ∀ x : Fin n → F, ∃ p : Fin k → List F, (∀ j, DegLT (p j) (d j)) ∧ ∀ i, x i = ∑ j, pv M (p j) (g j) i
  chain : ∀ a b : Fin k, a.val ≤ b.val → PDvd (f a) (f b)

def psum : {s : Nat} → (Fin s → List F) → List F
  | 0, _ => []
  | _+1, P => padd (P fz) (psum (fun t => P t.succ))

theorem coef_psum : ∀ {s : Nat} (P : Fin s → List F) (l : Nat), coef (psum P) l = ∑ t, coef (P t) l
  | 0, _, l => coef_nil l
  | _+1, P, l => by
    show coef (padd (P fz) (psum (fun t => P t.succ))) l = coef (P fz) l + ∑ t, coef (P t.succ) l
    rw [coef_padd, coef_psum]

theorem pv_psum {n : Nat} (M : Fin n → Fin n → F) :
    ∀ {s : Nat} (P : Fin s → List F) (x : Fin n → F) (i : Fin n), pv M (psum P) x i = ∑ t, pv M (P t) x i
  | 0, _, _, _ => rfl
  | _+1, P, x, i => by
    show pv M (padd (P fz) (psum (fun t => P t.succ))) x i = pv M (P fz) x i + ∑ t, pv M (P t.succ) x i
    rw [pv_padd, pv_psum]

def sel {s k : Nat} (σ : Fin s → Fin k) (Q : Fin s → List F) (j : Fin k) : List F :=
  psum (fun t => if σ t = j then Q t else [])

theorem coef_ite {s k : Nat} (σ : Fin s → Fin k) (Q : Fin s → List F) (j : Fin k) (t : Fin s) (l : Nat) :
    coef (if σ t = j then Q t else []) l = if σ t = j then coef (Q t) l else 0 := by
  by_cases h : σ t = j
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, coef_nil]

theorem coef_sel_at {s k : Nat} (σ : Fin s → Fin k) (hσ : ∀ a b, σ a = σ b → a = b) (Q : Fin s → List F)
    (t0 : Fin s) (l : Nat) : coef (sel σ Q (σ t0)) l = coef (Q t0) l := by
  show coef (psum _) l = _
  rw [coef_psum]
  refine (sum_congr (fun t => ?_)).trans (sum_ite_eq t0 (fun t => coef (Q t) l))
  rw [coef_ite]
  by_cases h : t = t0
  · rw [ite_eq_left (congrArg σ h), ite_eq_left h]
  · rw [ite_eq_right (fun e => h (hσ t t0 e)), ite_eq_right h]

theorem degLT_sel {s k : Nat} (σ : Fin s → Fin k) (Q : Fin s → List F) (d : Fin k → Nat)
    (hQ : ∀ t, DegLT (Q t) (d (σ t))) (j : Fin k) : DegLT (sel σ Q j) (d j) := by
  intro l hl
  show coef (psum _) l = 0
  rw [coef_psum]
  refine sum_eq_zero (fun t => ?_)
  rw [coef_ite]
  by_cases h : σ t = j
  · rw [ite_eq_left h]
    exact hQ t l (by rw [h]; exact hl)
  · rw [ite_eq_right h]

theorem pv_sel_sum {n s k : Nat} (M : Fin n → Fin n → F) (σ : Fin s → Fin k) (Q : Fin s → List F)
    (g : Fin k → Fin n → F) (i : Fin n) :
    ∑ j, pv M (sel σ Q j) (g j) i = ∑ t, pv M (Q t) (g (σ t)) i := by
  have e1 : ∀ j, pv M (sel σ Q j) (g j) i = ∑ t, pv M (if σ t = j then Q t else []) (g j) i :=
    fun j => pv_psum M _ (g j) i
  rw [sum_congr e1, sum_comm]
  refine sum_congr (fun t => ?_)
  refine (sum_congr (fun j => ?_)).trans (sum_ite_eq (σ t) (fun j => pv M (Q t) (g j) i))
  by_cases h : σ t = j
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)]
    rfl

theorem cyc_indep {n k s : Nat} {M : Fin n → Fin n → F} {g : Fin k → Fin n → F} {d : Fin k → Nat}
    {f : Fin k → List F} (C : RatCan M k g d f) (σ : Fin s → Fin k) (hσ : ∀ a b, σ a = σ b → a = b)
    (Q : Fin s → List F) (hQ : ∀ t, DegLT (Q t) (d (σ t))) (h0 : ∀ i, ∑ t, pv M (Q t) (g (σ t)) i = 0) :
    ∀ t l, coef (Q t) l = 0 := by
  intro t l
  rw [← coef_sel_at σ hσ Q t l]
  exact C.ind (sel σ Q) (degLT_sel σ Q d hQ) (fun i => (pv_sel_sum M σ Q g i).trans (h0 i)) (σ t) l

theorem jordan_family {n r k s : Nat} {M : Fin n → Fin n → F} {g : Fin k → Fin n → F} {d : Fin k → Nat}
    {f : Fin k → List F} (hR : BilinRankLE (bil (pencil M)) r) (C : RatCan M k g d f)
    (σ : Fin s → Fin k) (hσ : ∀ a b, σ a = σ b → a = b) (a : F) (u : Fin s → List F)
    (hu : ∀ t, PEq (f (σ t)) (pmul (pmul (lin1 a) (lin1 a)) (u t))) : n + s ≤ r := by
  let v : Fin s → List F := fun t => pmul (lin1 a) (u t)
  have hfv : ∀ t, PEq (f (σ t)) (pmul (lin1 a) (v t)) := fun t =>
    peq_trans (hu t) (pmul_assoc (lin1 a) (u t) (lin1 a))
  obtain ⟨D, hD⟩ := fin_choice (fun t => cofactor_deg (lin1_deg a) (lin1_top a) (C.deg (σ t)) (C.mon (σ t)) (hfv t))
  let x : Fin s → Fin n → F := fun t => pv M (u t) (g (σ t))
  let y : Fin s → Fin n → F := fun t => pv M (v t) (g (σ t))
  have hxy : ∀ t i, y t i = mv M (x t) i - a * x t i := fun t i =>
    (pv_pmul M (lin1 a) (u t) (g (σ t)) i).trans (pv_lin1 M a (x t) i)
  have hy0 : ∀ t i, mv M (y t) i = a * y t i := fun t i => by
    have e1 : pv M (lin1 a) (y t) i = 0 :=
      (pv_pmul M (lin1 a) (v t) (g (σ t)) i).symm.trans
        ((pv_peq M _ _ (peq_symm (hfv t)) (g (σ t)) i).trans (C.ann (σ t) i))
    rw [pv_lin1] at e1
    exact req_of_sub_zero e1
  have hind : Indep y := by
    intro c hc l
    have hQ : ∀ t, DegLT (psm (c t) (v t)) (d (σ t)) := fun t m hm => by
      obtain ⟨hv, _, he⟩ := hD t
      rw [coef_psm, hv m (by rw [Nat.add_comm]; rw [he]; exact hm), rmul_zero]
    have h0 : ∀ i, ∑ t, pv M (psm (c t) (v t)) (g (σ t)) i = 0 := fun i =>
      (sum_congr (fun t => pv_psm M (c t) (v t) (g (σ t)) i)).trans (hc i)
    have e1 := cyc_indep C σ hσ (fun t => psm (c t) (v t)) hQ h0 l (D l)
    rw [coef_psm, (hD l).2.1, rmul_one] at e1
    exact e1
  exact pencil_jordan M hR a x y hxy hy0 hind

def flist : {e : Nat} → (Fin e → F) → List F
  | 0, _ => []
  | _+1, c => c fz :: flist (fun t => c t.succ)

theorem flist_deg : ∀ {e : Nat} (c : Fin e → F), DegLT (flist c) e
  | 0, _ => fun l _ => coef_nil l
  | _+1, c => fun l hl => by
    cases l with
    | zero => exact absurd hl (Nat.not_succ_le_zero _)
    | succ l => exact flist_deg (fun t => c t.succ) l (Nat.le_of_succ_le_succ hl)

theorem flist_coef : ∀ {e : Nat} (c : Fin e → F) (a : Fin e), coef (flist c) a.val = c a
  | 0, _, a => a.elim0
  | _+1, _, ⟨0, _⟩ => rfl
  | e+1, c, ⟨j+1, hj⟩ => flist_coef (fun t : Fin e => c t.succ) ⟨j, Nat.lt_of_succ_lt_succ hj⟩

theorem pv_flist {n : Nat} (M : Fin n → Fin n → F) :
    ∀ {e : Nat} (c : Fin e → F) (w : Fin n → F) (i : Fin n), pv M (flist c) w i = ∑ a, c a * pw M a.val w i
  | 0, _, _, _ => rfl
  | _+1, c, w, i => by
    show c fz * w i + mv M (pv M (flist (fun t => c t.succ)) w) i = c fz * w i + ∑ a, c a.succ * mv M (pw M a.val w) i
    rw [mv_congr M (fun j => pv_flist M (fun t => c t.succ) w j) i, mv_lin]

theorem rootless_family {n r k s e' : Nat} {M : Fin n → Fin n → F} {g : Fin k → Fin n → F} {d : Fin k → Nat}
    {f : Fin k → List F} (hR : BilinRankLE (bil (pencil M)) r) (C : RatCan M k g d f)
    (σ : Fin s → Fin k) (hσ : ∀ a b, σ a = σ b → a = b) (h : Fin (e'+1) → F) (hroot : ∀ a, peval h a ≠ 0)
    (u : Fin s → List F) (hu : ∀ t, PEq (f (σ t)) (pmul (mlist h) (u t))) : n + s ≤ r := by
  obtain ⟨D, hD⟩ := fin_choice (fun t => cofactor_deg (mlist_deg h) (mlist_top h) (C.deg (σ t)) (C.mon (σ t)) (hu t))
  let w : Fin s → Fin n → F := fun t => pv M (u t) (g (σ t))
  let y : Fin ((e'+1) * s) → Fin n → F := fun m => pw M (p1 m).val (w (p2 m))
  have hw0 : ∀ t i, pe M h (w t) i = 0 := fun t i =>
    (pe_mlist M h (w t) i).trans ((pv_pmul M (mlist h) (u t) (g (σ t)) i).symm.trans
      ((pv_peq M _ _ (peq_symm (hu t)) (g (σ t)) i).trans (C.ann (σ t) i)))
  have hP : ∀ m i, pe M h (y m) i = 0 := fun m i => by
    show pe M h (pw M (p1 m).val (w (p2 m))) i = 0
    rw [pe_pw_comm, pw_congr M (p1 m).val (hw0 (p2 m)) i]
    exact isLin_zero (isLin_pw M _) i
  have hy : ∀ (a : Fin (e'+1)) (t : Fin s) i, y (pr a t) i = pw M a.val (w t) i := fun a t i => by
    show pw M (p1 (pr a t)).val (w (p2 (pr a t))) i = _
    rw [p1_pr, p2_pr]
  have hind : Indep y := by
    intro c hc m0
    let β : Fin s → List F := fun t => flist (fun a : Fin (e'+1) => c (pr a t))
    have hQ : ∀ t, DegLT (pmul (β t) (u t)) (d (σ t)) := fun t => by
      obtain ⟨hu1, _, he⟩ := hD t
      refine degLT_mono (degLT_pmul (u t) hu1 (β t) (flist_deg _)) ?_
      rw [← he]
      exact Nat.le_of_eq (by rw [Nat.add_assoc, Nat.add_comm (D t) 1, Nat.add_assoc])
    have h0 : ∀ i, ∑ t, pv M (pmul (β t) (u t)) (g (σ t)) i = 0 := fun i => by
      have e1 : ∀ t, pv M (pmul (β t) (u t)) (g (σ t)) i = ∑ a, c (pr a t) * y (pr a t) i := fun t => by
        rw [pv_pmul, pv_flist]
        exact sum_congr (fun a => by rw [hy])
      rw [sum_congr e1, ← sum_pair (e'+1) s (fun m => c m * y m i)]
      exact hc i
    have e2 := cyc_indep C σ hσ (fun t => pmul (β t) (u t)) hQ h0
    have e3 := zero_of_pmul_monic (hD (p2 m0)).1 (hD (p2 m0)).2.1 (β (p2 m0)) (e2 (p2 m0)) (p1 m0).val
    rw [flist_coef] at e3
    rw [← pr_p m0]
    exact e3
  have h1 := pencil_rootless M hR h hroot y hind hP
  have h2 : (e'+1) * (s + n) ≤ (e'+1) * r := by rw [Nat.mul_add]; exact h1
  have h3 := nle_of_mul_le (Nat.succ_pos e') h2
  lin [n, s, r] using h3

theorem fin_argmin {k : Nat} : ∀ {s : Nat} (σ : Fin (s+1) → Fin k), ∃ t0, ∀ t, (σ t0).val ≤ (σ t).val
  | 0, σ => ⟨fz, fun t => by
      cases fin_cases0 t with
      | inl h => rw [h]; exact Nat.le_refl _
      | inr h => obtain ⟨j, _⟩ := h; exact j.elim0⟩
  | _+1, σ => by
    obtain ⟨t1, ht1⟩ := fin_argmin (fun t => σ t.succ)
    cases Nat.lt_or_ge (σ fz).val (σ t1.succ).val with
    | inl hlt =>
      refine ⟨fz, fun t => ?_⟩
      cases fin_cases0 t with
      | inl h => rw [h]; exact Nat.le_refl _
      | inr h =>
        obtain ⟨j, hj⟩ := h
        rw [hj]
        exact Nat.le_trans (Nat.le_of_lt hlt) (ht1 j)
    | inr hge =>
      refine ⟨t1.succ, fun t => ?_⟩
      cases fin_cases0 t with
      | inl h => rw [h]; exact hge
      | inr h =>
        obtain ⟨j, hj⟩ := h
        rw [hj]
        exact ht1 j

theorem delta_lb {n r k s : Nat} {M : Fin n → Fin n → F} {g : Fin k → Fin n → F} {d : Fin k → Nat}
    {f : Fin k → List F} (hR : BilinRankLE (bil (pencil M)) r) (C : RatCan M k g d f)
    (σ : Fin s → Fin k) (hσ : ∀ a b, σ a = σ b → a = b) (hns : ∀ t, ¬ SFSplit (f (σ t)) (d (σ t))) :
    n + s ≤ r := by
  cases s with
  | zero =>
    obtain ⟨_, _, J, hJ, _⟩ := pencil_struct M hR
    lin [n, r, cnt J] using hJ
  | succ s' =>
    obtain ⟨t0, ht0⟩ := fin_argmin σ
    have hdv : ∀ w, PDvd w (f (σ t0)) → ∀ t, PDvd w (f (σ t)) := fun w hw t =>
      pdvd_trans hw (C.chain _ _ (ht0 t))
    cases Nat.lt_or_ge r (n + (s'+1)) with
    | inr hge => exact hge
    | inl hlt =>
      exfalso
      refine witness (d (σ t0)) (f (σ t0)) (C.deg _) (C.mon _) (hns t0) (fun a ha => ?_) (fun e h he hr hd => ?_)
      · obtain ⟨u, hu⟩ := fin_choice (fun t => hdv _ ha t)
        have h1 := jordan_family hR C σ hσ a u hu
        lin [n, s', r] using h1, hlt
      · cases e with
        | zero => exact absurd he (Nat.lt_irrefl 0)
        | succ e' =>
          obtain ⟨u, hu⟩ := fin_choice (fun t => hdv _ hd t)
          have h1 := rootless_family hR C σ hσ h hr u hu
          lin [n, s', r] using h1, hlt

end
end LocalAlgebraRank.CyclicKit
