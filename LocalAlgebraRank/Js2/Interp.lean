import LocalAlgebraRank.CyclicKit.Conv

/-!
# `LocalAlgebraRank.Js2.Interp`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.Js2
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit LocalAlgebraRank.PencilKit LocalAlgebraRank.CyclicKit

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [FieldOps F] [Fld F]

theorem ps_flist : ∀ {e : Nat} (c : Fin e → F) (a : F), ps (flist c) a = ∑ l, c l * fpw a l.val
  | 0, _, _ => rfl
  | _+1, c, a => by
    show c fz + a * ps (flist (fun t => c t.succ)) a = c fz * 1 + ∑ l, c l.succ * (a * fpw a l.val)
    rw [ps_flist (fun t => c t.succ) a, ← sum_mul_left]
    have e : ∀ l : Fin _, a * (c l.succ * fpw a l.val) = c l.succ * (a * fpw a l.val) := fun _ => by ring
    rw [sum_congr e, rmul_one]

theorem ps_psum' : ∀ {s : Nat} (P : Fin s → List F) (a : F), ps (psum P) a = ∑ t, ps (P t) a
  | 0, _, _ => rfl
  | _+1, P, a => by
    show ps (padd (P fz) (psum (fun t => P t.succ))) a = ps (P fz) a + ∑ t, ps (P t.succ) a
    rw [ps_padd, ps_psum']

theorem plin_monic : ∀ {D : Nat} (e : Fin D → F), DegLT (plin e) (D+1) ∧ coef (plin e) D = 1
  | 0, _ => ⟨degLT_len _, rfl⟩
  | D+1, e => by
    have ih := plin_monic (fun t => e t.succ)
    have hd := degLT_pmul _ ih.1 (lin1 (e fz)) (lin1_deg (e fz))
    have ht := coef_pmul_top _ ih.1 (lin1 (e fz)) (lin1_deg (e fz))
    rw [lin1_top, ih.2, CRing.one_mul, Nat.add_comm 1 D] at ht
    rw [Nat.add_comm 1 D] at hd
    exact ⟨hd, ht⟩

theorem ps_at_zero : ∀ (q : List F), ps q 0 = coef q 0
  | [] => rfl
  | b :: q => by show b + 0 * ps q 0 = b; ring

theorem coef_drop2 : ∀ (p : List F) (k : Nat), coef (p.drop 2) k = coef p (k+2)
  | [], k => by show coef [] k = coef [] (k+2); rw [coef_nil, coef_nil]
  | [_], k => by show coef [] k = coef [] (k+1); rw [coef_nil, coef_nil]
  | _ :: _ :: _, _ => rfl

theorem ps_drop2 : ∀ (p : List F) (a : F), ps p a = coef p 0 + a * (coef p 1 + a * ps (p.drop 2) a)
  | [], a => by show (0 : F) = 0 + a * (0 + a * 0); ring
  | [b], a => by show b + a * 0 = b + a * (0 + a * 0); ring
  | _ :: _ :: _, _ => rfl

theorem degLT_cons0 {q : List F} {D : Nat} (h : DegLT q D) : DegLT ((0 : F) :: q) (D+1)
  | 0, _ => rfl
  | k+1, hk => h k (Nat.le_of_succ_le_succ hk)

theorem degLT_psm' {D : Nat} (c : F) {p : List F} (h : DegLT p D) : DegLT (psm c p) D :=
  fun k hk => by rw [coef_psm, h k hk, rmul_zero]

theorem sub_ne_zero' {a b : F} (h : a ≠ b) : a - b ≠ 0 := fun e => h (req_of_sub_zero e)

def hL1 (PP : List F) : List F := psm (FieldOps.inv (coef PP 0)) ((0 : F) :: PP)

def hL0 (PP : List F) : List F :=
  psm (FieldOps.inv (coef PP 0)) (psub PP (psm (coef PP 1 * FieldOps.inv (coef PP 0)) ((0 : F) :: PP)))

def hH (PP : List F) : List F := (0 : F) :: (0 : F) :: PP

def hQ {M : Nat} (p : Fin M → F) (l : Fin M) : List F := sdiv (p l) (plin p)

def hLp {M : Nat} (p : Fin M → F) (l : Fin M) : List F :=
  psm (FieldOps.inv (p l * p l * ps (hQ p l) (p l))) ((0 : F) :: (0 : F) :: hQ p l)

section basis
variable {M : Nat} (p : Fin M → F) (hp0 : ∀ l, p l ≠ 0) (hpi : ∀ s t, p s = p t → s = t)
include hp0 in
theorem pi0_ne : coef (plin p) 0 ≠ 0 := fun h => by
  obtain ⟨t, ht⟩ := ps_plin_zero p 0 ((ps_at_zero _).trans h)
  exact hp0 t ht

theorem hQ_spec (l : Fin M) : PEq (plin p) (pmul (lin1 (p l)) (hQ p l)) := sdiv_root (ps_plin_root p l)

theorem hQ_deg (l : Fin M) : DegLT (hQ p l) M :=
  degLT_cancel_left (lin1_deg (p l)) (lin1_top (p l)) _
    (fun k hk => ((hQ_spec p l) k).symm.trans ((plin_monic p).1 k hk))

include hpi in
theorem hQ_root (l k : Fin M) (hkl : k ≠ l) : ps (hQ p l) (p k) = 0 := by
  have e1 := ps_peq _ _ (hQ_spec p l) (p k)
  rw [ps_plin_root, ps_pmul, ps_lin1] at e1
  have hne : p k - p l ≠ 0 := sub_ne_zero' (fun h => hkl (hpi _ _ h))
  cases fmul_eq_zero e1.symm with
  | inl h => exact absurd h hne
  | inr h => exact h

include hpi in
theorem hQ_self (l : Fin M) : ps (hQ p l) (p l) ≠ 0 := fun h => by
  apply sq_not_plin p hpi (p l)
  refine ⟨sdiv (p l) (hQ p l), ?_⟩
  have h2 : PEq (hQ p l) (pmul (lin1 (p l)) (sdiv (p l) (hQ p l))) := sdiv_root h
  exact peq_trans (hQ_spec p l) (peq_trans (pmul_peq_right h2 _) (peq_symm (pmul_assoc _ _ _)))

include hp0 in
theorem hL1_c0 : coef (hL1 (plin p)) 0 = 0 := by
  show FieldOps.inv (coef (plin p) 0) * 0 = 0
  exact rmul_zero _

include hp0 in
theorem hL1_c1 : coef (hL1 (plin p)) 1 = 1 := by
  unfold hL1
  rw [coef_psm]
  show FieldOps.inv (coef (plin p) 0) * coef (plin p) 0 = 1
  exact finv_mul (pi0_ne p hp0)

include hp0 in
theorem hL0_c0 : coef (hL0 (plin p)) 0 = 1 := by
  unfold hL0
  rw [coef_psm, coef_psub, coef_psm]
  show FieldOps.inv (coef (plin p) 0) * (coef (plin p) 0 - coef (plin p) 1 * FieldOps.inv (coef (plin p) 0) * 0) = 1
  rw [rmul_zero, rsub_zero']
  exact finv_mul (pi0_ne p hp0)

include hp0 in
theorem hL0_c1 : coef (hL0 (plin p)) 1 = 0 := by
  unfold hL0
  rw [coef_psm, coef_psub, coef_psm]
  show FieldOps.inv (coef (plin p) 0) * (coef (plin p) 1 - coef (plin p) 1 * FieldOps.inv (coef (plin p) 0) * coef (plin p) 0) = 0
  have h1 := finv_mul (pi0_ne p hp0)
  have e : FieldOps.inv (coef (plin p) 0) * (coef (plin p) 1 - coef (plin p) 1 * FieldOps.inv (coef (plin p) 0) * coef (plin p) 0)
      = FieldOps.inv (coef (plin p) 0) * coef (plin p) 1 * (1 - FieldOps.inv (coef (plin p) 0) * coef (plin p) 0) := by ring
  rw [e, h1]
  ring

theorem hLp_c0 (l : Fin M) : coef (hLp p l) 0 = 0 := by
  unfold hLp; rw [coef_psm]; exact rmul_zero _

theorem hLp_c1 (l : Fin M) : coef (hLp p l) 1 = 0 := by
  unfold hLp; rw [coef_psm]; exact rmul_zero _

theorem hL0_root (k : Fin M) : ps (hL0 (plin p)) (p k) = 0 := by
  unfold hL0
  rw [ps_psm, ps_psub, ps_psm]
  show FieldOps.inv (coef (plin p) 0) * (ps (plin p) (p k) - coef (plin p) 1 * FieldOps.inv (coef (plin p) 0)
    * (0 + p k * ps (plin p) (p k))) = 0
  rw [ps_plin_root]
  ring

theorem hL1_root (k : Fin M) : ps (hL1 (plin p)) (p k) = 0 := by
  unfold hL1
  rw [ps_psm]
  show FieldOps.inv (coef (plin p) 0) * (0 + p k * ps (plin p) (p k)) = 0
  rw [ps_plin_root]
  ring

theorem hH_root (k : Fin M) : ps (hH (plin p)) (p k) = 0 := by
  show (0 : F) + p k * (0 + p k * ps (plin p) (p k)) = 0
  rw [ps_plin_root]
  ring

include hp0 hpi in
theorem hLp_root (l k : Fin M) : ps (hLp p l) (p k) = if k = l then 1 else 0 := by
  unfold hLp
  rw [ps_psm]
  show FieldOps.inv (p l * p l * ps (hQ p l) (p l)) * (0 + p k * (0 + p k * ps (hQ p l) (p k))) = _
  by_cases h : k = l
  · rw [ite_eq_left h, h]
    have hne : p l * p l * ps (hQ p l) (p l) ≠ 0 :=
      fmul_ne_zero (fmul_ne_zero (hp0 l) (hp0 l)) (hQ_self p hpi l)
    have e : FieldOps.inv (p l * p l * ps (hQ p l) (p l)) * (0 + p l * (0 + p l * ps (hQ p l) (p l)))
        = FieldOps.inv (p l * p l * ps (hQ p l) (p l)) * (p l * p l * ps (hQ p l) (p l)) := by ring
    rw [e]
    exact finv_mul hne
  · rw [ite_eq_right h, hQ_root p hpi l k h]
    ring

theorem hL0_deg : DegLT (hL0 (plin p)) (M+2) :=
  degLT_psm' _ (degLT_psub (degLT_mono (plin_monic p).1 (Nat.le_succ _))
    (degLT_psm' _ (degLT_cons0 (plin_monic p).1)))

theorem hL1_deg : DegLT (hL1 (plin p)) (M+2) := degLT_psm' _ (degLT_cons0 (plin_monic p).1)

theorem hLp_deg (l : Fin M) : DegLT (hLp p l) (M+2) :=
  degLT_psm' _ (degLT_cons0 (degLT_cons0 (hQ_deg p l)))

theorem hH_deg : DegLT (hH (plin p)) (M+3) := degLT_cons0 (degLT_cons0 (plin_monic p).1)

theorem hH_top : coef (hH (plin p)) (M+2) = 1 := (plin_monic p).2

end basis

def hR {M : Nat} (p : Fin M → F) (P : List F) : List F :=
  padd (psm (coef P 0) (hL0 (plin p))) (padd (psm (coef P 1) (hL1 (plin p)))
    (padd (psum (fun l => psm (ps P (p l)) (hLp p l))) (psm (coef P (M+2)) (hH (plin p)))))

theorem hR_coef {M : Nat} (p : Fin M → F) (P : List F) (k : Nat) :
    coef (hR p P) k = coef P 0 * coef (hL0 (plin p)) k + (coef P 1 * coef (hL1 (plin p)) k
      + ((∑ l, ps P (p l) * coef (hLp p l) k) + coef P (M+2) * coef (hH (plin p)) k)) := by
  unfold hR
  rw [coef_padd, coef_psm, coef_padd, coef_psm, coef_padd, coef_psum, coef_psm]
  rw [sum_congr (fun l => coef_psm (ps P (p l)) (hLp p l) k)]

theorem hR_ps {M : Nat} (p : Fin M → F) (P : List F) (a : F) :
    ps (hR p P) a = coef P 0 * ps (hL0 (plin p)) a + (coef P 1 * ps (hL1 (plin p)) a
      + ((∑ l, ps P (p l) * ps (hLp p l) a) + coef P (M+2) * ps (hH (plin p)) a)) := by
  unfold hR
  rw [ps_padd, ps_psm, ps_padd, ps_psm, ps_padd, ps_psum', ps_psm]
  rw [sum_congr (fun l => ps_psm (ps P (p l)) (hLp p l) a)]

theorem hermite_interp {M : Nat} (p : Fin M → F) (hp0 : ∀ l, p l ≠ 0) (hpi : ∀ s t, p s = p t → s = t)
    (P : List F) (hP : DegLT P (M+3)) (k : Nat) :
    coef P k = coef P 0 * coef (hL0 (plin p)) k + (coef P 1 * coef (hL1 (plin p)) k
      + ((∑ l, ps P (p l) * coef (hLp p l) k) + coef P (M+2) * coef (hH (plin p)) k)) := by
  have hE0 : coef (psub P (hR p P)) 0 = 0 := by
    rw [coef_psub, hR_coef, hL0_c0 p hp0, hL1_c0 p hp0,
      sum_eq_zero (fun l => by rw [hLp_c0 p l, rmul_zero])]
    show coef P 0 - (coef P 0 * 1 + (coef P 1 * 0 + (0 + coef P (M+2) * 0))) = 0
    ring
  have hE1 : coef (psub P (hR p P)) 1 = 0 := by
    rw [coef_psub, hR_coef, hL0_c1 p hp0, hL1_c1 p hp0,
      sum_eq_zero (fun l => by rw [hLp_c1 p l, rmul_zero])]
    show coef P 1 - (coef P 0 * 0 + (coef P 1 * 1 + (0 + coef P (M+2) * 0))) = 0
    ring
  have hEr : ∀ t, ps (psub P (hR p P)) (p t) = 0 := fun t => by
    rw [ps_psub, hR_ps, hL0_root p t, hL1_root p t, hH_root p t]
    have hs : (∑ l, ps P (p l) * ps (hLp p l) (p t)) = ps P (p t) := by
      refine (sum_congr (fun l => ?_)).trans (sum_ite_eq' t (fun l => ps P (p l)))
      rw [hLp_root p hp0 hpi l t]
      by_cases h : t = l
      · rw [ite_eq_left h, ite_eq_left h, rmul_one]
      · rw [ite_eq_right h, ite_eq_right h, rmul_zero]
    rw [hs]
    ring
  have hEd : DegLT (psub P (hR p P)) (M+2) := fun j hj => by
    rw [coef_psub, hR_coef, hL0_deg p j hj, hL1_deg p j hj,
      sum_eq_zero (fun l => by rw [hLp_deg p l j hj, rmul_zero])]
    cases Nat.lt_or_ge (M+2) j with
    | inl hlt =>
      rw [hP j hlt, hH_deg p j hlt]
      ring
    | inr hge =>
      rw [Nat.le_antisymm hge hj, hH_top p]
      ring
  have hFd : DegLT ((psub P (hR p P)).drop 2) M := fun j hj =>
    (coef_drop2 _ j).trans (hEd (j+2) (Nat.add_le_add_right hj 2))
  have hFr : ∀ t, ps ((psub P (hR p P)).drop 2) (p t) = 0 := fun t => by
    have e1 := ps_drop2 (psub P (hR p P)) (p t)
    rw [hEr t, hE0, hE1] at e1
    have e2 : p t * (p t * ps ((psub P (hR p P)).drop 2) (p t)) = 0 := by
      have e3 : (0 : F) + p t * (0 + p t * ps ((psub P (hR p P)).drop 2) (p t))
          = p t * (p t * ps ((psub P (hR p P)).drop 2) (p t)) := by ring
      rw [← e3]; exact e1.symm
    cases fmul_eq_zero e2 with
    | inl h => exact absurd h (hp0 t)
    | inr h =>
      cases fmul_eq_zero h with
      | inl h' => exact absurd h' (hp0 t)
      | inr h' => exact h'
  have hF0 := zero_of_roots p hpi _ hFd hFr
  have hEall : ∀ j, coef (psub P (hR p P)) j = 0 := fun j =>
    match j with
    | 0 => hE0
    | 1 => hE1
    | j+2 => (coef_drop2 _ j).symm.trans (hF0 j)
  have e := req_of_sub_zero ((coef_psub P (hR p P) k).symm.trans (hEall k))
  exact e.trans (hR_coef p P k)

end
end LocalAlgebraRank.Js2
