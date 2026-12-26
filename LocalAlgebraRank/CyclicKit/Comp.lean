import LocalAlgebraRank.CyclicKit.Cyc

/-!
# `LocalAlgebraRank.CyclicKit.Comp`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.CyclicKit
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit LocalAlgebraRank.PencilKit

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [FieldOps F] [Fld F]

theorem comp_mv_shift {n' : Nat} (f : Fin (n'+1) → F) (z : Fin (n'+1) → F)
    (hz : z ⟨n', Nat.lt_succ_self n'⟩ = 0) (i : Fin (n'+1)) :
    mv (comp f) z i = ∑ j, (if i.val = j.val + 1 then z j else 0) := by
  have e1 : ∀ j : Fin (n'+1), comp f i j * z j
      = (if i.val = j.val + 1 then z j else 0) - (if j = ⟨n', Nat.lt_succ_self n'⟩ then f i * z j else 0) := by
    intro j
    show ((if i.val = j.val + 1 then 1 else 0) - (if j.val + 1 = n' + 1 then f i else 0)) * z j = _
    by_cases h2 : j = ⟨n', Nat.lt_succ_self n'⟩
    · rw [ite_eq_left (show j.val + 1 = n' + 1 by rw [h2]), ite_eq_left h2]
      by_cases h1 : i.val = j.val + 1
      · rw [ite_eq_left h1, ite_eq_left h1]; ring
      · rw [ite_eq_right h1, ite_eq_right h1]; ring
    · rw [ite_eq_right (fun e => h2 (Fin.ext (Nat.succ.inj e))), ite_eq_right h2]
      by_cases h1 : i.val = j.val + 1
      · rw [ite_eq_left h1, ite_eq_left h1]; ring
      · rw [ite_eq_right h1, ite_eq_right h1]; ring
  show ∑ j, comp f i j * z j = _
  rw [sum_congr e1, sum_sub, sum_ite_eq, hz, rmul_zero]
  ring

theorem shift_zero {n' : Nat} (z : Fin (n'+1) → F) :
    ∑ j, (if (fz : Fin (n'+1)).val = j.val + 1 then z j else 0) = 0 :=
  sum_eq_zero (fun _ => ite_eq_right (fun e => Nat.noConfusion e))

theorem shift_succ {n' : Nat} (z : Fin (n'+1) → F) (j0 : Fin n') :
    ∑ j, (if (j0.succ).val = j.val + 1 then z j else 0) = z ⟨j0.val, Nat.lt_succ_of_lt j0.isLt⟩ := by
  refine (sum_single ⟨j0.val, Nat.lt_succ_of_lt j0.isLt⟩ _
    (fun j hj => ite_eq_right (fun e => hj (Fin.ext (Nat.succ.inj e).symm)))).trans ?_
  exact ite_eq_left rfl

theorem pv_comp_e0 {n' : Nat} (f : Fin (n'+1) → F) :
    ∀ (p : List F), DegLT p (n'+1) → ∀ i : Fin (n'+1), pv (comp f) p (ev fz) i = coef p i.val
  | [], _, i => (coef_nil _).symm
  | b :: q, hp, i => by
    have hq : DegLT q n' := degLT_cons hp
    have ih := pv_comp_e0 f q (degLT_mono hq (Nat.le_succ n'))
    have hz : pv (comp f) q (ev fz) ⟨n', Nat.lt_succ_self n'⟩ = 0 := (ih _).trans (hq n' (Nat.le_refl _))
    show b * ev fz i + mv (comp f) (pv (comp f) q (ev fz)) i = coef (b :: q) i.val
    rw [comp_mv_shift f _ hz i]
    cases fin_cases0 i with
    | inl h =>
      rw [h, shift_zero]
      show b * (if (fz : Fin (n'+1)) = fz then 1 else 0) + 0 = b
      rw [ite_eq_left rfl]
      ring
    | inr h =>
      obtain ⟨j0, hj⟩ := h
      rw [hj, shift_succ, ih]
      show b * (if j0.succ = (fz : Fin (n'+1)) then 1 else 0) + coef q j0.val = coef q j0.val
      rw [ite_eq_right (succ_ne_fz j0)]
      ring

def xpow : Nat → List F
  | 0 => [1]
  | l+1 => 0 :: xpow l

theorem pv_xpow {n : Nat} (M : Fin n → Fin n → F) (x : Fin n → F) :
    ∀ (l : Nat) (i : Fin n), pv M (xpow l) x i = pw M l x i
  | 0, i => by
    show 1 * x i + mv M (fun _ => 0) i = x i
    rw [mv_zero]
    ring
  | l+1, i => by
    show 0 * x i + mv M (pv M (xpow l) x) i = mv M (pw M l x) i
    rw [mv_congr M (pv_xpow M x l) i, rzero_mul, CRing.zero_add]

theorem xpow_deg : ∀ l, DegLT (xpow l : List F) (l+1)
  | 0 => fun m hm => by
    cases m with
    | zero => exact absurd hm (Nat.not_succ_le_zero 0)
    | succ m => exact coef_nil m
  | l+1 => fun m hm => by
    cases m with
    | zero => exact absurd hm (Nat.not_succ_le_zero _)
    | succ m => exact xpow_deg l m (Nat.le_of_succ_le_succ hm)

theorem coef_xpow_self : ∀ l, coef (xpow l : List F) l = 1
  | 0 => rfl
  | l+1 => coef_xpow_self l

theorem coef_xpow_ne : ∀ l m, l ≠ m → coef (xpow l : List F) m = 0
  | 0, 0, h => absurd rfl h
  | 0, m+1, _ => coef_nil m
  | _+1, 0, _ => rfl
  | l+1, m+1, h => coef_xpow_ne l m (fun e => h (congrArg (· + 1) e))

theorem comp_ann {n' : Nat} (f : Fin (n'+1) → F) (i : Fin (n'+1)) :
    pv (comp f) (mlist f) (ev fz) i = 0 := by
  rw [← pe_mlist]
  have hl : ∀ (l : Fin (n'+1)) (j : Fin (n'+1)), pw (comp f) l.val (ev fz) j = coef (xpow l.val) j.val :=
    fun l j => (pv_xpow _ _ l.val j).symm.trans (pv_comp_e0 f (xpow l.val) (degLT_mono (xpow_deg l.val) l.isLt) j)
  have hlast : ∀ j : Fin (n'+1), pw (comp f) n' (ev fz) j = ev ⟨n', Nat.lt_succ_self n'⟩ j := fun j => by
    rw [hl ⟨n', Nat.lt_succ_self n'⟩ j]
    show coef (xpow n') j.val = if j = ⟨n', Nat.lt_succ_self n'⟩ then 1 else 0
    by_cases h : j = ⟨n', Nat.lt_succ_self n'⟩
    · rw [ite_eq_left h, h]; exact coef_xpow_self n'
    · rw [ite_eq_right h]; exact coef_xpow_ne n' j.val (fun e => h (Fin.ext e.symm))
  have htop : pw (comp f) (n'+1) (ev fz) i = - f i := by
    show mv (comp f) (pw (comp f) n' (ev fz)) i = _
    rw [mv_congr (comp f) hlast i, mv_ev]
    show (if i.val = n' + 1 then 1 else 0) - (if n' + 1 = n' + 1 then f i else 0) = -f i
    have hne : ¬ (i.val = n' + 1) := fun e => Nat.lt_irrefl (n'+1) (by
      have h1 := i.isLt
      rw [e] at h1
      exact h1)
    rw [ite_eq_right hne, ite_eq_left rfl]
    ring
  have hsum : ∑ l, f l * pw (comp f) l.val (ev fz) i = f i := by
    refine (sum_congr (fun l => ?_)).trans (sum_ite_eq i f)
    rw [hl l i]
    by_cases h : l = i
    · rw [ite_eq_left h, h, coef_xpow_self, rmul_one]
    · rw [ite_eq_right h, coef_xpow_ne l.val i.val (fun e => h (Fin.ext e)), rmul_zero]
  show pw (comp f) (n'+1) (ev fz) i + ∑ l, f l * pw (comp f) l.val (ev fz) i = 0
  rw [htop, hsum, CRing.neg_add]

theorem fin1_eq (a : Fin 1) : a = fz := by
  cases fin_cases0 a with
  | inl h => exact h
  | inr h => obtain ⟨j, _⟩ := h; exact j.elim0

theorem comp_ratcan {n' : Nat} (f : Fin (n'+1) → F) :
    RatCan (comp f) 1 (fun _ => ev fz) (fun _ => n'+1) (fun _ => mlist f) where
  deg := fun _ => mlist_deg f
  mon := fun _ => mlist_top f
  ann := fun _ i => comp_ann f i
  ind := fun p hp h0 j l => by
    rw [fin1_eq j]
    cases Nat.lt_or_ge l (n'+1) with
    | inl hl =>
      have e : pv (comp f) (p fz) (ev fz) ⟨l, hl⟩ + 0 = 0 := h0 ⟨l, hl⟩
      rw [radd_zero, pv_comp_e0 f (p fz) (hp fz) ⟨l, hl⟩] at e
      exact e
    | inr hl => exact hp fz l hl
  span := fun x => ⟨fun _ => flist x, fun _ => flist_deg x, fun i => by
    show x i = pv (comp f) (flist x) (ev fz) i + 0
    rw [radd_zero, pv_comp_e0 f _ (flist_deg x) i, flist_coef]⟩
  chain := fun _ _ _ => ⟨[1], fun k => ((pmul_comm (mlist f) [1] k).trans (coef_one_mul _ k)).symm⟩

theorem comp_delta_lb {n' r : Nat} (f : Fin (n'+1) → F) (hR : BilinRankLE (bil (pencil (comp f))) r)
    (hns : ¬ SFSplit (mlist f) (n'+1)) : n' + 2 ≤ r := by
  have h := delta_lb (s := 1) hR (comp_ratcan f) (fun _ : Fin 1 => (fz : Fin 1))
    (fun a b _ => (fin1_eq a).trans (fin1_eq b).symm) (fun _ => hns)
  exact h

theorem sfsplit_roots {D : Nat} (f : Fin D → F) (h : SFSplit (mlist f) D) :
    ∃ e : Fin D → F, (∀ s t, e s = e t → s = t) ∧ ∀ t, peval f (e t) = 0 := by
  obtain ⟨e, he, hpe⟩ := h
  exact ⟨e, he, fun t => (peval_mlist f (e t)).trans ((ps_peq _ _ hpe (e t)).trans (ps_plin_root e t))⟩

theorem cyclic_block_lb_again {n' r : Nat} (f : Fin (n'+1) → F)
    (hno : ¬ ∃ e : Fin (n'+1) → F, (∀ s t, e s = e t → s = t) ∧ ∀ t, peval f (e t) = 0)
    (hR : BilinRankLE (bil (pencil (comp f))) r) : n' + 2 ≤ r :=
  comp_delta_lb f hR (fun h => hno (sfsplit_roots f h))

end
end LocalAlgebraRank.CyclicKit
