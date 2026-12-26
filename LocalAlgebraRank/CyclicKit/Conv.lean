import LocalAlgebraRank.CyclicKit.Comp

/-!
# `LocalAlgebraRank.CyclicKit.Conv`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.CyclicKit
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit LocalAlgebraRank.PencilKit

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [FieldOps F] [Fld F]

theorem rsub_zero' (a : F) : a - 0 = a := by ring

def psub (p q : List F) : List F := padd p (psm (-1) q)

theorem coef_psub (p q : List F) (k : Nat) : coef (psub p q) k = coef p k - coef q k := by
  show coef (padd p (psm (-1) q)) k = _
  rw [coef_padd, coef_psm]
  ring

theorem pv_psub {n : Nat} (M : Fin n → Fin n → F) (p q : List F) (x : Fin n → F) (i : Fin n) :
    pv M (psub p q) x i = pv M p x i - pv M q x i := by
  show pv M (padd p (psm (-1) q)) x i = _
  rw [pv_padd, pv_psm]
  ring

theorem ps_psub (p q : List F) (a : F) : ps (psub p q) a = ps p a - ps q a := by
  show ps (padd p (psm (-1) q)) a = _
  rw [ps_padd, ps_psm]
  ring

theorem degLT_psub {p q : List F} {D : Nat} (hp : DegLT p D) (hq : DegLT q D) : DegLT (psub p q) D :=
  fun k hk => by rw [coef_psub, hp k hk, hq k hk, rsub_self]

def plc {m : Nat} (c : Fin m → F) (P : Fin m → List F) : List F := psum (fun l => psm (c l) (P l))

theorem coef_plc {m : Nat} (c : Fin m → F) (P : Fin m → List F) (k : Nat) :
    coef (plc c P) k = ∑ l, c l * coef (P l) k := by
  show coef (psum _) k = _
  rw [coef_psum]
  exact sum_congr (fun l => coef_psm _ _ _)

theorem pv_plc {n m : Nat} (M : Fin n → Fin n → F) (c : Fin m → F) (P : Fin m → List F) (x : Fin n → F)
    (i : Fin n) : pv M (plc c P) x i = ∑ l, c l * pv M (P l) x i := by
  show pv M (psum _) x i = _
  rw [pv_psum]
  exact sum_congr (fun l => pv_psm M _ _ _ _)

theorem degLT_plc {m : Nat} (c : Fin m → F) {P : Fin m → List F} {D : Nat} (h : ∀ l, DegLT (P l) D) :
    DegLT (plc c P) D := fun k hk => by
  rw [coef_plc]
  exact sum_eq_zero (fun l => by rw [h l k hk, rmul_zero])

theorem pv_vsum {n J : Nat} (M : Fin n → Fin n → F) (p : List F) (z : Fin J → Fin n → F) (i : Fin n) :
    pv M p (fun i => ∑ j, z j i) i = ∑ j, pv M p (z j) i := by
  have h1 : ∀ i', (fun i => ∑ j, z j i) i' = lc (fun _ => (1 : F)) z i' := fun i' =>
    sum_congr (fun j => (CRing.one_mul _).symm)
  rw [pv_congr M p h1 i, (isLin_pv M p).lin]
  exact sum_congr (fun j => CRing.one_mul _)

theorem pmul_psub_left (q p p' : List F) : PEq (pmul (psub p p') q) (psub (pmul p q) (pmul p' q)) := fun k => by
  show coef (pmul (padd p (psm (-1) p')) q) k = coef (padd (pmul p q) (psm (-1) (pmul p' q))) k
  rw [pmul_padd_left q p _ k, coef_padd, coef_padd, pmul_psm_left (-1) q p' k]

theorem pmul_psm_right (c : F) (p q : List F) : PEq (pmul p (psm c q)) (psm c (pmul p q)) := fun k => by
  rw [pmul_comm p (psm c q) k, pmul_psm_left c p q k, coef_psm, coef_psm, pmul_comm q p k]

theorem cancel_left {h : List F} {e : Nat} (hh : DegLT h (e+1)) (hm : coef h e = 1) {A B : List F}
    (hAB : PEq (pmul h A) (pmul h B)) : PEq A B := by
  have h0 : ∀ k, coef (pmul (psub A B) h) k = 0 := fun k => by
    rw [pmul_psub_left h A B k, coef_psub, pmul_comm A h k, pmul_comm B h k, hAB k, rsub_self]
  intro k
  have e1 := zero_of_pmul_monic hh hm (psub A B) h0 k
  rw [coef_psub] at e1
  exact req_of_sub_zero e1

theorem zero_of_pmul_left {h : List F} {e : Nat} (hh : DegLT h (e+1)) (hm : coef h e = 1) (A : List F)
    (h0 : ∀ k, coef (pmul h A) k = 0) : ∀ k, coef A k = 0 :=
  zero_of_pmul_monic hh hm A (fun k => (pmul_comm A h k).trans (h0 k))

theorem lin_red (a : F) {f P : List F} {D : Nat} (hf : DegLT f (D+1)) (hfm : coef f D = 1) (hP : DegLT P D) :
    DegLT (psub (pmul (lin1 a) P) (psm (coef P (D - 1)) f)) D := by
  intro k hk
  rw [coef_psub, coef_psm, coef_lin1_mul]
  cases D with
  | zero =>
    have hP0 : ∀ k, coef P k = 0 := fun k => hP k (Nat.zero_le k)
    rw [hP0 k, hP0 (0 - 1)]
    cases k with
    | zero => show -a * 0 + 0 - 0 * coef f 0 = 0; ring
    | succ k => show -a * 0 + coef P k - 0 * coef f (k+1) = 0; rw [hP0 k]; ring
  | succ D =>
    rw [hP k hk]
    cases k with
    | zero => exact absurd hk (Nat.not_succ_le_zero _)
    | succ k =>
      show -a * 0 + coef P k - coef P D * coef f (k+1) = 0
      cases Nat.lt_or_ge D k with
      | inl hlt => rw [hP k hlt, hf (k+1) (Nat.succ_le_succ hlt)]; ring
      | inr hge =>
        have hkD : k = D := Nat.le_antisymm hge (Nat.le_of_succ_le_succ hk)
        rw [hkD, hfm]
        ring

theorem coords_lc {n k m : Nat} (M : Fin n → Fin n → F) (g : Fin k → Fin n → F) (y : Fin m → Fin n → F)
    (p : Fin m → Fin k → List F) (hy : ∀ l i, y l i = ∑ j, pv M (p l j) (g j) i) (c : Fin m → F) (i : Fin n) :
    lc c y i = ∑ j, pv M (plc c (fun l => p l j)) (g j) i := by
  have e1 : ∀ l, c l * y l i = ∑ j, c l * pv M (p l j) (g j) i := fun l => by
    rw [hy l i, sum_mul_left]
  show ∑ l, c l * y l i = _
  rw [sum_congr e1, sum_comm]
  exact sum_congr (fun j => (pv_plc M c (fun l => p l j) (g j) i).symm)

theorem ps_plin_zero : ∀ {D : Nat} (e : Fin D → F) (a : F), ps (plin e) a = 0 → ∃ t, e t = a
  | 0, _, a, h => absurd (show (1 : F) + a * 0 = 0 from h) (fun h' => Fld.one_ne_zero (by rw [← h']; ring))
  | _+1, e, a, h => by
    have h1 : ps (lin1 (e fz)) a * ps (plin (fun t => e t.succ)) a = 0 := (ps_pmul _ _ a).symm.trans h
    rw [ps_lin1] at h1
    cases fmul_eq_zero h1 with
    | inl h2 => exact ⟨fz, (req_of_sub_zero h2).symm⟩
    | inr h2 =>
      obtain ⟨t, ht⟩ := ps_plin_zero (fun t => e t.succ) a h2
      exact ⟨t.succ, ht⟩

theorem ps_sq_mul (a : F) (u : List F) : ps (pmul (pmul (lin1 a) (lin1 a)) u) a = 0 := by
  rw [ps_pmul, ps_pmul, ps_lin1, rsub_self, rzero_mul, rzero_mul]

theorem sq_not_plin : ∀ {D : Nat} (e : Fin D → F), (∀ s t, e s = e t → s = t) → ∀ a : F,
    PDvd (pmul (lin1 a) (lin1 a)) (plin e) → False
  | 0, _, _, a, ⟨u, hu⟩ => by
    have h1 := ps_peq _ _ hu a
    rw [ps_sq_mul] at h1
    exact Fld.one_ne_zero (by rw [← h1]; show (1 : F) = 1 + a * 0; ring)
  | D+1, e, he, a, ⟨u, hu⟩ => by
    have hLL := lin1_deg a
    have hsplit : PEq (plin e) (pmul (lin1 (e fz)) (plin (fun t => e t.succ))) := peq_refl _
    have hG0 : ∀ t : Fin D, e t.succ ≠ e fz := fun t h => succ_ne_fz t (he _ _ h)
    have h1 := ps_peq _ _ hu a
    rw [ps_sq_mul] at h1
    show False
    cases fzero_em (e fz - a) with
    | inl h0 =>
      have ha : e fz = a := req_of_sub_zero h0
      have h2 : PEq (pmul (lin1 a) (plin (fun t => e t.succ))) (pmul (lin1 a) (pmul (lin1 a) u)) := by
        intro k
        have e3 := hu k
        rw [hsplit k, ha] at e3
        exact e3.trans (pmul_assoc (lin1 a) u (lin1 a) k)
      have h3 := cancel_left (lin1_deg a) (lin1_top a) h2
      have h4 : ps (plin (fun t => e t.succ)) a = 0 := by
        rw [ps_peq _ _ h3 a, ps_pmul, ps_lin1, rsub_self, rzero_mul]
      obtain ⟨t, ht⟩ := ps_plin_zero (fun t => e t.succ) a h4
      exact hG0 t (ht.trans ha.symm)
    | inr hne =>
      have h5 : ps (plin (fun t => e t.succ)) a = 0 := by
        have e3 : ps (lin1 (e fz)) a * ps (plin (fun t => e t.succ)) a = 0 := (ps_pmul _ _ a).symm.trans h1
        rw [ps_lin1] at e3
        cases fmul_eq_zero e3 with
        | inl e4 => exact absurd (by rw [← rneg_neg (e fz - a)]; rw [show -(e fz - a) = a - e fz by ring, e4, rneg_zero]) hne
        | inr e4 => exact e4
      have hG := sdiv_root h5

      have h6 : PEq (pmul (lin1 a) (pmul (lin1 (e fz)) (sdiv a (plin (fun t => e t.succ)))))
          (pmul (lin1 a) (pmul (lin1 a) u)) := by
        intro k
        refine Eq.trans ?_ ((hu k).trans (pmul_assoc (lin1 a) u (lin1 a) k))
        rw [hsplit k, pmul_peq_right hG (lin1 (e fz)) k, ← pmul_assoc (lin1 (e fz)) _ (lin1 a) k,
          pmul_peq_left _ _ _ (pmul_comm (lin1 a) (lin1 (e fz))) k, pmul_assoc]
      have h7 := cancel_left (lin1_deg a) (lin1_top a) h6
      have h8 : ps (sdiv a (plin (fun t => e t.succ))) a = 0 := by
        have e3 := ps_peq _ _ h7 a
        rw [ps_pmul, ps_pmul, ps_lin1, ps_lin1, rsub_self, rzero_mul] at e3
        cases fmul_eq_zero e3 with
        | inl e4 => exact absurd (by rw [← rneg_neg (e fz - a)]; rw [show -(e fz - a) = a - e fz by ring, e4, rneg_zero]) hne
        | inr e4 => exact e4
      have hG' := sdiv_root h8
      refine sq_not_plin (fun t => e t.succ) (fun s t h => fin_succ_inj (he _ _ h)) a
        ⟨sdiv a (sdiv a (plin (fun t => e t.succ))), fun k => ?_⟩
      rw [hG k, pmul_peq_right hG' (lin1 a) k]
      exact (pmul_assoc (lin1 a) _ (lin1 a) k).symm

theorem sq_not_sfsplit {f : List F} {D : Nat} (hs : SFSplit f D) (a : F) (hd : PDvd (pmul (lin1 a) (lin1 a)) f) :
    False := by
  obtain ⟨e, he, hfe⟩ := hs
  obtain ⟨u, hu⟩ := hd
  exact sq_not_plin e he a ⟨u, peq_trans (peq_symm hfe) hu⟩

theorem conv_jordan {n k s m : Nat} {M : Fin n → Fin n → F} {g : Fin k → Fin n → F} {d : Fin k → Nat}
    {f : Fin k → List F} (C : RatCan M k g d f) (a : F) (σ : Fin s → Fin k)
    (hcov : ∀ j, (∀ t, σ t ≠ j) → ¬ PDvd (pmul (lin1 a) (lin1 a)) (f j))
    (x y : Fin m → Fin n → F) (hxy : ∀ l i, y l i = mv M (x l) i - a * x l i)
    (hy0 : ∀ l i, mv M (y l) i = a * y l i) (hind : Indep y) : m ≤ s := by
  cases Nat.lt_or_ge s m with
  | inr h => exact h
  | inl hsm =>
  exfalso
  obtain ⟨py, hpy⟩ := fin_choice (fun l => C.span (y l))
  obtain ⟨px, hpx⟩ := fin_choice (fun l => C.span (x l))
  obtain ⟨c, ⟨l0, hl0⟩, hc⟩ := exists_kernel (fun t l => coef (py l (σ t)) (d (σ t) - 1)) hsm
  let P : Fin k → List F := fun j => plc c (fun l => py l j)
  let S : Fin k → List F := fun j => plc c (fun l => px l j)
  have hPd : ∀ j, DegLT (P j) (d j) := fun j => degLT_plc c (fun l => (hpy l).1 j)
  have hSd : ∀ j, DegLT (S j) (d j) := fun j => degLT_plc c (fun l => (hpx l).1 j)
  have hV : ∀ i, lc c y i = ∑ j, pv M (P j) (g j) i := coords_lc M g y py (fun l => (hpy l).2) c
  have hU : ∀ i, lc c x i = ∑ j, pv M (S j) (g j) i := coords_lc M g x px (fun l => (hpx l).2) c

  have hVk : ∀ i, mv M (lc c y) i - a * lc c y i = 0 := fun i => by
    have e2 : ∑ l, c l * mv M (y l) i = a * ∑ l, c l * y l i := by
      rw [← sum_mul_left]
      exact sum_congr (fun l => by rw [hy0 l i]; ring)
    show mv M (fun i => ∑ l, c l * y l i) i - a * ∑ l, c l * y l i = 0
    rw [mv_lin, e2, rsub_self]
  have hVi : ∀ i, lc c y i = mv M (lc c x) i - a * lc c x i := fun i => by
    show ∑ l, c l * y l i = mv M (fun i => ∑ l, c l * x l i) i - a * ∑ l, c l * x l i
    rw [mv_lin, ← sum_mul_left, ← sum_sub]
    exact sum_congr (fun l => by rw [hxy l i]; ring)
  have hLsum : ∀ (Q : Fin k → List F) (z : Fin n → F), (∀ i, z i = ∑ j, pv M (Q j) (g j) i) →
      ∀ i, ∑ j, pv M (pmul (lin1 a) (Q j)) (g j) i = mv M z i - a * z i := fun Q z hz i => by
    rw [sum_congr (fun j => pv_pmul M (lin1 a) (Q j) (g j) i), ← pv_vsum M (lin1 a) (fun j => pv M (Q j) (g j)) i,
      pv_congr M (lin1 a) (fun i' => (hz i').symm) i, pv_lin1]

  have hR1 : ∀ j l', coef (psub (pmul (lin1 a) (P j)) (psm (coef (P j) (d j - 1)) (f j))) l' = 0 :=
    C.ind _ (fun j => lin_red a (C.deg j) (C.mon j) (hPd j)) (fun i => by
      rw [sum_congr (fun j => by rw [pv_psub, pv_psm, C.ann j i, rmul_zero]), sum_congr (fun j => rsub_zero' _),
        hLsum P (lc c y) hV i, hVk i])
  have hR2 : ∀ j l', coef (psub (P j) (psub (pmul (lin1 a) (S j)) (psm (coef (S j) (d j - 1)) (f j)))) l' = 0 :=
    C.ind _ (fun j => degLT_psub (hPd j) (lin_red a (C.deg j) (C.mon j) (hSd j))) (fun i => by
      rw [sum_congr (fun j => by rw [pv_psub, pv_psub, pv_psm, C.ann j i, rmul_zero]),
        sum_congr (fun j => by rw [rsub_zero']), sum_sub, ← hV i, hLsum S (lc c x) hU i, ← hVi i, rsub_self])
  have hPz : ∀ j l', coef (P j) l' = 0 := by
    intro j
    have hLP : ∀ l', coef (pmul (lin1 a) (P j)) l' = coef (P j) (d j - 1) * coef (f j) l' := fun l' => by
      have e1 := hR1 j l'
      rw [coef_psub, coef_psm] at e1
      exact req_of_sub_zero e1
    cases fzero_em (coef (P j) (d j - 1)) with
    | inl h0 =>
      exact zero_of_pmul_left (lin1_deg a) (lin1_top a) (P j) (fun l' => by rw [hLP l', h0, rzero_mul])
    | inr hne =>
      exfalso
      cases fin_em' (fun t => σ t = j) with
      | inl hex =>
        obtain ⟨t, ht⟩ := hex
        apply hne
        have e1 : dot (fun l => coef (py l (σ t)) (d (σ t) - 1)) c = 0 := hc t
        show coef (plc c (fun l => py l j)) (d j - 1) = 0
        rw [coef_plc, ← ht]
        exact (sum_congr (fun l => CRing.mul_comm _ _)).trans e1
      | inr hall =>
        apply hcov j hall
        have hfa : ps (f j) a = 0 := by
          have e1 := ps_peq _ (psm (coef (P j) (d j - 1)) (f j)) (fun l' => (hLP l').trans (coef_psm _ _ _).symm) a
          rw [ps_pmul, ps_lin1, rsub_self, rzero_mul, ps_psm] at e1
          cases fmul_eq_zero e1.symm with
          | inl e2 => exact absurd e2 hne
          | inr e2 => exact e2
        have hPa : ps (P j) a = 0 := by
          have e1 := ps_peq _ [] (fun l' => (hR2 j l').trans (coef_nil l').symm) a
          rw [ps_psub, ps_psub, ps_pmul, ps_lin1, rsub_self, rzero_mul, ps_psm, hfa, rmul_zero] at e1
          have e2 : ps (P j) a - (0 - 0) = ps (P j) a := by ring
          rw [e2] at e1
          exact e1
        have hPQ := sdiv_root hPa
        let cinv := FieldOps.inv (coef (P j) (d j - 1))
        refine ⟨psm cinv (sdiv a (P j)), fun l' => ?_⟩
        rw [pmul_assoc (lin1 a) _ (lin1 a) l', pmul_peq_right (pmul_psm_right cinv (lin1 a) _) (lin1 a) l',
          pmul_psm_right cinv (lin1 a) _ l', coef_psm, ← pmul_peq_right hPQ (lin1 a) l', hLP l',
          ← CRing.mul_assoc, finv_mul hne, CRing.one_mul]
  apply hl0
  apply hind c (fun i => by rw [hV i]; exact sum_eq_zero (fun j => pv_zero_of M (P j) (hPz j) (g j) i)) l0

theorem pmul_padd_right (p q q' : List F) : PEq (pmul p (padd q q')) (padd (pmul p q) (pmul p q')) := fun k => by
  rw [pmul_comm p (padd q q') k, pmul_padd_left p q q' k, coef_padd, coef_padd, pmul_comm q p k, pmul_comm q' p k]

theorem pdiv_exists {f : List F} {d : Nat} (hf : DegLT f (d+1)) (hfm : coef f d = 1) :
    ∀ (N : Nat) (p : List F), DegLT p (d + N) → ∃ q r : List F, DegLT r d ∧ PEq p (padd (pmul f q) r)
  | 0, p, hp => ⟨[], p, hp, fun k => by rw [coef_padd, coef_pmul_zero_r f [] coef_nil k, CRing.zero_add]⟩
  | N+1, p, hp => by
    let c := coef p (d + N)
    let p' := psub p (psm c (pmul f (xpow N)))
    have hbound := degLT_pmul (xpow N) (xpow_deg N) f hf
    have htop : coef (pmul f (xpow N)) (d + N) = 1 := by
      rw [coef_pmul_top (xpow N) (xpow_deg N) f hf, hfm, coef_xpow_self, rmul_one]
    have hp' : DegLT p' (d + N) := fun k hk => by
      show coef (psub p (psm c (pmul f (xpow N)))) k = 0
      rw [coef_psub, coef_psm]
      cases Nat.lt_or_ge (d + N) k with
      | inl hlt => rw [hp k hlt, hbound k hlt, rmul_zero, rsub_self]
      | inr hge =>
        rw [Nat.le_antisymm hge hk, htop, rmul_one]
        exact rsub_self _
    obtain ⟨q', r, hr, hqr⟩ := pdiv_exists hf hfm N p' hp'
    refine ⟨padd q' (psm c (xpow N)), r, hr, fun k => ?_⟩
    have e1 := hqr k
    show coef p k = coef (padd (pmul f (padd q' (psm c (xpow N)))) r) k
    rw [coef_padd, pmul_padd_right f q' _ k, coef_padd, pmul_psm_right c f (xpow N) k, coef_psm]
    rw [coef_padd] at e1
    have e2 : coef p' k = coef p k - c * coef (pmul f (xpow N)) k := by
      show coef (psub p (psm c (pmul f (xpow N)))) k = _
      rw [coef_psub, coef_psm]
    rw [e2] at e1
    have e3 : coef p k = (coef p k - c * coef (pmul f (xpow N)) k) + c * coef (pmul f (xpow N)) k := by ring
    rw [e3, e1]
    ring

theorem zero_of_roots : ∀ {D : Nat} (e : Fin D → F), (∀ s t, e s = e t → s = t) → ∀ (p : List F),
    DegLT p D → (∀ t, ps p (e t) = 0) → ∀ k, coef p k = 0
  | 0, _, _, p, hp, _ => degLT_zero hp
  | D+1, e, he, p, hp, hr => by
    have hpq := sdiv_root (hr fz)
    have hq : DegLT (sdiv (e fz) p) D := degLT_cancel_left (lin1_deg (e fz)) (lin1_top (e fz)) _
      (fun k hk => (hpq k).symm.trans (hp k hk))
    have hq0 := zero_of_roots (fun t => e t.succ) (fun s t h => fin_succ_inj (he _ _ h)) (sdiv (e fz) p) hq
      (fun t => by
        have e1 := hr t.succ
        rw [ps_peq _ _ hpq, ps_pmul, ps_lin1] at e1
        cases fmul_eq_zero e1 with
        | inl e2 => exact absurd (he _ _ (req_of_sub_zero e2)) (succ_ne_fz t)
        | inr e2 => exact e2)
    intro k
    rw [hpq k]
    exact coef_pmul_zero_r _ _ hq0 k

theorem pmul_psum_left (q : List F) : ∀ {s : Nat} (P : Fin s → List F),
    PEq (pmul (psum P) q) (psum (fun t => pmul (P t) q))
  | 0, _ => fun _ => rfl
  | _+1, P => fun k => by
    show coef (pmul (padd (P fz) (psum (fun t => P t.succ))) q) k
      = coef (padd (pmul (P fz) q) (psum (fun t => pmul (P t.succ) q))) k
    rw [pmul_padd_left q _ _ k, coef_padd, coef_padd, pmul_psum_left q (fun t => P t.succ) k]

theorem coef_pmul_plc {m : Nat} (h : List F) (c : Fin m → F) (P : Fin m → List F) (k : Nat) :
    coef (pmul h (plc c P)) k = ∑ l, c l * coef (pmul h (P l)) k := by
  rw [pmul_comm h (plc c P) k]
  show coef (pmul (psum _) h) k = _
  rw [pmul_psum_left h _ k, coef_psum]
  exact sum_congr (fun l => by rw [pmul_psm_left (c l) h (P l) k, coef_psm, pmul_comm (P l) h k])

theorem conv_rootless {n k s m e' : Nat} {M : Fin n → Fin n → F} {g : Fin k → Fin n → F} {d : Fin k → Nat}
    {f : Fin k → List F} (C : RatCan M k g d f) (h : Fin (e'+1) → F) (hroot : ∀ a, peval h a ≠ 0)
    (σ : Fin s → Fin k) (hcov : ∀ j, (∀ t, σ t ≠ j) → ¬ ¬ SFSplit (f j) (d j))
    (y : Fin m → Fin n → F) (hind : Indep y) (hP : ∀ l i, pe M h (y l) i = 0) : m ≤ (e'+1) * s := by
  cases Nat.lt_or_ge ((e'+1) * s) m with
  | inr hge => exact hge
  | inl hsm =>
  exfalso
  let H : List F := mlist h
  obtain ⟨py, hpy⟩ := fin_choice (fun l => C.span (y l))
  have hdiv : ∀ l j, ∃ q : List F, ∃ r : List F, DegLT r (d j) ∧ PEq (pmul H (py l j)) (padd (pmul (f j) q) r) :=
    fun l j => pdiv_exists (C.deg j) (C.mon j) _ _ (degLT_mono (degLT_len _) (Nat.le_add_left _ _))
  obtain ⟨q, hq⟩ := fin_choice (fun l => fin_choice (fun j => hdiv l j))
  obtain ⟨r, hr⟩ := fin_choice (fun l => fin_choice (fun j => hq l j))

  have hr0 : ∀ l j k', coef (r l j) k' = 0 := fun l => C.ind (r l) (fun j => ((hr l) j).1) (fun i => by
    have e1 : ∀ j, pv M (r l j) (g j) i = pv M (pmul H (py l j)) (g j) i := fun j => by
      rw [pv_peq M _ _ ((hr l) j).2 (g j) i, pv_padd]
      have e2 : pv M (pmul (f j) (q l j)) (g j) i = 0 := by
        rw [pv_peq M _ _ (pmul_comm (f j) (q l j)) (g j) i, pv_pmul,
          pv_congr M (q l j) (fun i' => C.ann j i') i]
        exact isLin_zero (isLin_pv M (q l j)) i
      rw [e2, CRing.zero_add]
    rw [sum_congr e1, sum_congr (fun j => pv_pmul M H (py l j) (g j) i), ← pv_vsum M H (fun j => pv M (py l j) (g j)) i,
      pv_congr M H (fun i' => ((hpy l).2 i').symm) i, ← pe_mlist]
    exact hP l i)
  have hHq : ∀ l j, PEq (pmul H (py l j)) (pmul (f j) (q l j)) := fun l j k' => by
    rw [((hr l) j).2 k', coef_padd, hr0 l j k', radd_zero]
  have hqd : ∀ l j, DegLT (q l j) (e'+1) := fun l j => by
    apply degLT_cancel_left (C.deg j) (C.mon j)
    intro k' hk'
    rw [← hHq l j k']
    cases hdj : d j with
    | zero =>
      have hp0 : ∀ k, coef (py l j) k = 0 := fun k => ((hpy l).1 j) k (by rw [hdj]; exact Nat.zero_le k)
      exact coef_pmul_zero_r H _ hp0 k'
    | succ B =>
      have hpB : DegLT (py l j) (B+1) := by rw [← hdj]; exact (hpy l).1 j
      exact degLT_pmul (py l j) hpB H (mlist_deg h) k' (by rw [hdj] at hk'; exact hk')
  obtain ⟨c, ⟨l0, hl0⟩, hc⟩ :=
    exists_kernel (fun (m' : Fin ((e'+1) * s)) l => coef (q l (σ (p2 m'))) (p1 m').val) hsm
  let P : Fin k → List F := fun j => plc c (fun l => py l j)
  let Q : Fin k → List F := fun j => plc c (fun l => q l j)
  have hPd : ∀ j, DegLT (P j) (d j) := fun j => degLT_plc c (fun l => (hpy l).1 j)
  have hV : ∀ i, lc c y i = ∑ j, pv M (P j) (g j) i := coords_lc M g y py (fun l => (hpy l).2) c
  have hHPQ : ∀ j, PEq (pmul H (P j)) (pmul (f j) (Q j)) := fun j k' => by
    rw [coef_pmul_plc, coef_pmul_plc]
    exact sum_congr (fun l => by rw [hHq l j k'])
  have hPz : ∀ j k', coef (P j) k' = 0 := by
    intro j
    cases fin_em' (fun t => σ t = j) with
    | inl hex =>
      obtain ⟨t, ht⟩ := hex
      have hQ0 : ∀ a, coef (Q j) a = 0 := fun a => by
        show coef (plc c (fun l => q l j)) a = 0
        rw [coef_plc]
        cases Nat.lt_or_ge a (e'+1) with
        | inl ha =>
          have e1 : dot (fun l => coef (q l (σ (p2 (pr ⟨a, ha⟩ t)))) (p1 (pr ⟨a, ha⟩ t)).val) c = 0 := hc _
          rw [p1_pr, p2_pr, ht] at e1
          exact (sum_congr (fun l => CRing.mul_comm _ _)).trans e1
        | inr ha => exact sum_eq_zero (fun l => by rw [hqd l j a ha, rmul_zero])
      exact zero_of_pmul_left (mlist_deg h) (mlist_top h) (P j)
        (fun k' => by rw [hHPQ j k']; exact coef_pmul_zero_r _ _ hQ0 k')
    | inr hall =>
      intro k'
      cases fzero_em (coef (P j) k') with
      | inl hz => exact hz
      | inr hnz =>
      exfalso
      refine hcov j hall (fun hs => ?_)
      obtain ⟨ε, hε, hfε⟩ := hs
      refine hnz (zero_of_roots ε hε (P j) (hPd j) (fun t => ?_) k')
      have e1 := ps_peq _ _ (hHPQ j) (ε t)
      rw [ps_pmul, ps_pmul, ps_peq _ _ hfε (ε t), ps_plin_root, rzero_mul, ← peval_mlist] at e1
      cases fmul_eq_zero e1 with
      | inl e2 => exact absurd e2 (hroot (ε t))
      | inr e2 => exact e2
  apply hl0
  apply hind c (fun i => by rw [hV i]; exact sum_eq_zero (fun j => pv_zero_of M (P j) (hPz j) (g j) i)) l0

theorem jordan_blocks_not_split {k : Nat} {d : Fin k → Nat} {f : Fin k → List F} (a : F) (j : Fin k)
    (hd : PDvd (pmul (lin1 a) (lin1 a)) (f j)) : ¬ SFSplit (f j) (d j) :=
  fun hs => sq_not_sfsplit hs a hd

end
end LocalAlgebraRank.CyclicKit
