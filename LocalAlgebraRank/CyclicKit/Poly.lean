import LocalAlgebraRank.PencilKit.Pencil

/-!
# `LocalAlgebraRank.CyclicKit.Poly`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.CyclicKit
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit LocalAlgebraRank.PencilKit

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [FieldOps F] [Fld F]

def coef : List F → Nat → F
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: p, k+1 => coef p k

def PEq (p q : List F) : Prop := ∀ k, coef p k = coef q k

def DegLT (p : List F) (D : Nat) : Prop := ∀ k, D ≤ k → coef p k = 0

def padd : List F → List F → List F
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

def psm (c : F) : List F → List F
  | [] => []
  | a :: p => (c * a) :: psm c p

def pmul : List F → List F → List F
  | [], _ => []
  | a :: p, q => padd (psm a q) (0 :: pmul p q)

def PDvd (w f : List F) : Prop := ∃ u : List F, PEq f (pmul w u)

theorem peq_refl (p : List F) : PEq p p := fun _ => rfl
theorem peq_symm {p q : List F} (h : PEq p q) : PEq q p := fun k => (h k).symm
theorem peq_trans {p q r : List F} (h1 : PEq p q) (h2 : PEq q r) : PEq p r := fun k => (h1 k).trans (h2 k)

theorem coef_nil (k : Nat) : coef ([] : List F) k = 0 := by cases k <;> rfl

theorem coef_padd : ∀ (p q : List F) (k : Nat), coef (padd p q) k = coef p k + coef q k
  | [], q, k => by show coef q k = coef [] k + coef q k; rw [coef_nil, CRing.zero_add]
  | a :: p, [], k => by show coef (a :: p) k = coef (a :: p) k + coef [] k; rw [coef_nil, radd_zero]
  | a :: p, b :: q, 0 => rfl
  | a :: p, b :: q, k+1 => coef_padd p q k

theorem coef_psm (c : F) : ∀ (p : List F) (k : Nat), coef (psm c p) k = c * coef p k
  | [], k => by show coef [] k = c * coef [] k; rw [coef_nil, rmul_zero]
  | a :: p, 0 => rfl
  | a :: p, k+1 => coef_psm c p k

theorem coef_cons0 (p : List F) : ∀ k, coef ((0 : F) :: p) k = (match k with | 0 => 0 | k+1 => coef p k)
  | 0 => rfl
  | _+1 => rfl

theorem coef_pmul_cons (a : F) (p q : List F) (k : Nat) :
    coef (pmul (a :: p) q) k = a * coef q k + coef ((0 : F) :: pmul p q) k := by
  show coef (padd (psm a q) (0 :: pmul p q)) k = _
  rw [coef_padd, coef_psm]

theorem coef_pmul_zero (q : List F) : ∀ (p : List F), (∀ k, coef p k = 0) → ∀ k, coef (pmul p q) k = 0
  | [], _, k => coef_nil k
  | a :: p, hp, k => by
    rw [coef_pmul_cons]
    have ha : a = 0 := hp 0
    rw [ha, rzero_mul, CRing.zero_add]
    cases k with
    | zero => rfl
    | succ k => exact coef_pmul_zero q p (fun k => hp (k+1)) k

theorem pmul_peq_left (q : List F) : ∀ (p p' : List F), PEq p p' → PEq (pmul p q) (pmul p' q)
  | [], p', h => fun k => by
    rw [coef_pmul_zero q p' (fun k => ((h k).symm.trans (coef_nil k))) k]; exact coef_nil k
  | a :: p, [], h => fun k => by
    rw [coef_pmul_zero q (a :: p) (fun k => (h k).trans (coef_nil k)) k]; exact (coef_nil k).symm
  | a :: p, b :: p', h => fun k => by
    rw [coef_pmul_cons, coef_pmul_cons]
    have hab : a = b := h 0
    rw [hab]
    cases k with
    | zero => rfl
    | succ k =>
      show b * coef q (k+1) + coef (pmul p q) k = b * coef q (k+1) + coef (pmul p' q) k
      rw [pmul_peq_left q p p' (fun k => h (k+1)) k]

theorem pmul_peq_right {q q' : List F} (h : PEq q q') : ∀ (p : List F), PEq (pmul p q) (pmul p q')
  | [] => fun _ => rfl
  | a :: p => fun k => by
    rw [coef_pmul_cons, coef_pmul_cons, h k]
    cases k with
    | zero => rfl
    | succ k =>
      show a * coef q' (k+1) + coef (pmul p q) k = a * coef q' (k+1) + coef (pmul p q') k
      rw [pmul_peq_right h p k]

theorem pmul_padd_left (q : List F) :
    ∀ (p p' : List F), PEq (pmul (padd p p') q) (padd (pmul p q) (pmul p' q))
  | [], p' => fun k => by
    show coef (pmul p' q) k = coef (padd [] (pmul p' q)) k
    rw [coef_padd, coef_nil, CRing.zero_add]
  | a :: p, [] => fun k => by
    show coef (pmul (a :: p) q) k = coef (padd (pmul (a :: p) q) []) k
    rw [coef_padd (pmul (a :: p) q) [] k, coef_nil, radd_zero]
  | a :: p, b :: p' => fun k => by
    show coef (pmul ((a + b) :: padd p p') q) k = _
    rw [coef_padd, coef_pmul_cons, coef_pmul_cons, coef_pmul_cons]
    cases k with
    | zero =>
      show (a + b) * coef q 0 + 0 = a * coef q 0 + 0 + (b * coef q 0 + 0)
      ring
    | succ k =>
      show (a + b) * coef q (k+1) + coef (pmul (padd p p') q) k
        = a * coef q (k+1) + coef (pmul p q) k + (b * coef q (k+1) + coef (pmul p' q) k)
      rw [pmul_padd_left q p p' k, coef_padd]
      ring

theorem pmul_psm_left (c : F) (q : List F) : ∀ (p : List F), PEq (pmul (psm c p) q) (psm c (pmul p q))
  | [] => fun k => rfl
  | a :: p => fun k => by
    show coef (pmul ((c * a) :: psm c p) q) k = _
    rw [coef_psm, coef_pmul_cons, coef_pmul_cons]
    cases k with
    | zero =>
      show c * a * coef q 0 + 0 = c * (a * coef q 0 + 0)
      ring
    | succ k =>
      show c * a * coef q (k+1) + coef (pmul (psm c p) q) k = c * (a * coef q (k+1) + coef (pmul p q) k)
      rw [pmul_psm_left c q p k, coef_psm]
      ring

theorem pmul_assoc (q r : List F) : ∀ (p : List F), PEq (pmul (pmul p q) r) (pmul p (pmul q r))
  | [] => fun _ => rfl
  | a :: p => fun k => by
    show coef (pmul (padd (psm a q) (0 :: pmul p q)) r) k = _
    rw [pmul_padd_left r (psm a q) (0 :: pmul p q) k, coef_padd, pmul_psm_left a r q k, coef_psm,
      coef_pmul_cons, coef_pmul_cons, rzero_mul, CRing.zero_add]
    cases k with
    | zero => rfl
    | succ k =>
      exact congrArg (fun z => a * coef (pmul q r) (k+1) + z) (pmul_assoc q r p k)

theorem pmul_cons_right (b : F) (q : List F) :
    ∀ (p : List F), PEq (pmul p (b :: q)) (padd (psm b p) ((0 : F) :: pmul p q))
  | [] => fun k => by
    show coef [] k = coef (padd [] [0]) k
    show coef [] k = coef [(0 : F)] k
    cases k with
    | zero => rfl
    | succ k => exact (coef_nil k).trans (coef_nil k).symm
  | a :: p => fun k => by
    rw [coef_pmul_cons, coef_padd, coef_psm]
    cases k with
    | zero =>
      show a * b + 0 = b * a + 0
      ring
    | succ k =>
      show a * coef q k + coef (pmul p (b :: q)) k = b * coef p k + coef (pmul (a :: p) q) k
      rw [pmul_cons_right b q p k, coef_padd, coef_psm, coef_pmul_cons]
      cases k with
      | zero =>
        show a * coef q 0 + (b * coef p 0 + coef ((0 : F) :: pmul p q) 0) = b * coef p 0 + (a * coef q 0 + 0)
        show a * coef q 0 + (b * coef p 0 + 0) = b * coef p 0 + (a * coef q 0 + 0)
        ring
      | succ k =>
        show a * coef q (k+1) + (b * coef p (k+1) + coef (pmul p q) k)
          = b * coef p (k+1) + (a * coef q (k+1) + coef (pmul p q) k)
        ring

theorem pmul_comm : ∀ (p q : List F), PEq (pmul p q) (pmul q p)
  | [], q => fun k => by
    show coef [] k = coef (pmul q []) k
    rw [coef_nil, coef_pmul_zero_right q k]
  | a :: p, q => fun k => by
    rw [coef_pmul_cons, pmul_cons_right a p q k, coef_padd, coef_psm]
    cases k with
    | zero => rfl
    | succ k =>
      show a * coef q (k+1) + coef (pmul p q) k = a * coef q (k+1) + coef (pmul q p) k
      rw [pmul_comm p q k]
where
  coef_pmul_zero_right : ∀ (q : List F) (k : Nat), coef (pmul q []) k = 0
    | [], k => coef_nil k
    | b :: q, k => by
      rw [coef_pmul_cons, coef_nil, rmul_zero, CRing.zero_add]
      cases k with
      | zero => rfl
      | succ k => exact coef_pmul_zero_right q k

theorem pdvd_trans {w f g : List F} (h1 : PDvd w f) (h2 : PDvd f g) : PDvd w g := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨u', hu'⟩ := h2
  exact ⟨pmul u u', peq_trans hu' (peq_trans (pmul_peq_left u' f _ hu) (pmul_assoc u u' w))⟩

theorem pdvd_mul_right {w f : List F} (u : List F) (h : PEq f (pmul u w)) : PDvd w f :=
  ⟨u, peq_trans h (pmul_comm u w)⟩

theorem coef_len : ∀ (p : List F) (k : Nat), p.length ≤ k → coef p k = 0
  | [], k, _ => coef_nil k
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: p, k+1, h => coef_len p k (Nat.le_of_succ_le_succ h)

theorem degLT_len (p : List F) : DegLT p p.length := fun k hk => coef_len p k hk

theorem degLT_mono {p : List F} {D D' : Nat} (h : DegLT p D) (hD : D ≤ D') : DegLT p D' :=
  fun k hk => h k (Nat.le_trans hD hk)

theorem degLT_cons {a : F} {p : List F} {D : Nat} (h : DegLT (a :: p) (D+1)) : DegLT p D :=
  fun k hk => h (k+1) (Nat.succ_le_succ hk)

theorem degLT_zero {p : List F} (h : DegLT p 0) (k : Nat) : coef p k = 0 := h k (Nat.zero_le k)

theorem coef_pmul_top (q : List F) {B : Nat} (hq : DegLT q (B+1)) :
    ∀ (p : List F) {A : Nat}, DegLT p (A+1) → coef (pmul p q) (A + B) = coef p A * coef q B
  | [], A, _ => by
    show coef [] (A + B) = coef [] A * coef q B
    rw [coef_nil, coef_nil, rzero_mul]
  | a :: p, 0, hp => by
    have hp0 : ∀ k, coef p k = 0 := fun k => hp (k+1) (Nat.succ_le_succ (Nat.zero_le k))
    rw [Nat.zero_add, coef_pmul_cons]
    cases B with
    | zero => show a * coef q 0 + 0 = a * coef q 0; rw [radd_zero]
    | succ B =>
      show a * coef q (B+1) + coef (pmul p q) B = a * coef q (B+1)
      rw [coef_pmul_zero q p hp0 B, radd_zero]
  | a :: p, A+1, hp => by
    rw [Nat.succ_add, coef_pmul_cons]
    show a * coef q (A + B + 1) + coef (pmul p q) (A + B) = coef p A * coef q B
    rw [hq (A + B + 1) (Nat.succ_le_succ (Nat.le_add_left B A)), rmul_zero, CRing.zero_add]
    exact coef_pmul_top q hq p (degLT_cons hp)

theorem degLT_pmul (q : List F) {B : Nat} (hq : DegLT q (B+1)) :
    ∀ (p : List F) {A : Nat}, DegLT p (A+1) → DegLT (pmul p q) (A + B + 1)
  | [], _, _ => fun k _ => coef_nil k
  | a :: p, 0, hp => fun k hk => by
    have hp0 : ∀ k, coef p k = 0 := fun k => hp (k+1) (Nat.succ_le_succ (Nat.zero_le k))
    rw [coef_pmul_cons, hq k (by lin [k, B] using hk), rmul_zero, CRing.zero_add]
    cases k with
    | zero => rfl
    | succ k => exact coef_pmul_zero q p hp0 k
  | a :: p, A+1, hp => fun k hk => by
    rw [coef_pmul_cons, hq k (by lin [k, A, B] using hk), rmul_zero, CRing.zero_add]
    cases k with
    | zero => rfl
    | succ k => exact degLT_pmul q hq p (degLT_cons hp) k (by lin [k, A, B] using hk)

theorem degLT_cancel_left {h : List F} {e : Nat} (hh : DegLT h (e+1)) (hm : coef h e = 1) (v : List F)
    {D : Nat} (hv : DegLT (pmul h v) (D + e)) : DegLT v D := by
  have key : ∀ N, DegLT v (D + N) → DegLT v D := by
    intro N
    induction N with
    | zero => exact fun h => h
    | succ N ih =>
      intro hN
      apply ih
      have htop : coef v (D + N) = 0 := by
        have hN' : DegLT v ((D + N) + 1) := hN
        have e1 := coef_pmul_top v hN' h hh
        rw [hm, CRing.one_mul, hv (e + (D + N)) (by lin [e, D, N])] at e1
        exact e1.symm
      intro k hk
      cases Nat.lt_or_ge (D + N) k with
      | inl hlt => exact hN k hlt
      | inr hge => rw [Nat.le_antisymm hge hk]; exact htop
  exact key v.length (degLT_mono (degLT_len v) (Nat.le_add_left _ _))

theorem zero_of_pmul_monic {q : List F} {B : Nat} (hq : DegLT q (B+1)) (hm : coef q B = 1) (β : List F)
    (h0 : ∀ k, coef (pmul β q) k = 0) : ∀ k, coef β k = 0 := by
  have key : ∀ N, DegLT β N → DegLT β 0 := by
    intro N
    induction N with
    | zero => exact fun h => h
    | succ N ih =>
      intro hN
      apply ih
      have htop : coef β N = 0 := by
        have e1 := coef_pmul_top q hq β hN
        rw [hm, rmul_one, h0] at e1
        exact e1.symm
      intro k hk
      cases Nat.lt_or_ge N k with
      | inl hlt => exact hN k hlt
      | inr hge => rw [Nat.le_antisymm hge hk]; exact htop
  exact degLT_zero (key β.length (degLT_len β))

theorem coef_pmul_zero_r (h u : List F) (hz0 : ∀ k, coef u k = 0) (k : Nat) : coef (pmul h u) k = 0 := by
  rw [pmul_comm h u k]; exact coef_pmul_zero h u hz0 k

theorem cofactor_deg {h f u : List F} {e d : Nat} (hh : DegLT h (e+1)) (hm : coef h e = 1)
    (hf : DegLT f (d+1)) (hfm : coef f d = 1) (hu : PEq f (pmul h u)) :
    ∃ D, DegLT u (D+1) ∧ coef u D = 1 ∧ e + D = d := by
  have hz : (∀ k, coef u k = 0) → False := fun hz0 => by
    have e1 := hfm
    rw [hu d, coef_pmul_zero_r h u hz0 d] at e1
    exact Fld.one_ne_zero e1.symm
  have hfu : ∀ X, d + 1 ≤ X → DegLT (pmul h u) X := fun X hX k hk =>
    (hu k).symm.trans (hf k (Nat.le_trans hX hk))
  cases Nat.lt_or_ge (d+1) e with
  | inl hlt =>
    have h1 : DegLT (pmul h u) (0 + e) := by
      rw [Nat.zero_add]; exact hfu e (Nat.le_of_lt hlt)
    exact absurd (degLT_zero (degLT_cancel_left hh hm u h1)) hz
  | inr hge =>
    have hD0 : e + ((d+1) - e) = d + 1 := nadd_sub_of_le hge
    generalize (d+1) - e = D0 at hD0
    have h1 : DegLT (pmul h u) (D0 + e) := hfu (D0 + e) (by rw [Nat.add_comm D0 e, hD0]; exact Nat.le_refl _)
    have h2 := degLT_cancel_left hh hm u h1
    cases D0 with
    | zero => exact absurd (degLT_zero h2) hz
    | succ D =>
      have hed : e + D = d := by
        have h3 : e + D + 1 = d + 1 := hD0
        exact nadd_right_cancel h3
      refine ⟨D, h2, ?_, hed⟩
      have e1 := coef_pmul_top u h2 h hh
      rw [hm, CRing.one_mul, hed, ← hu d, hfm] at e1
      exact e1.symm

def pv {n : Nat} (M : Fin n → Fin n → F) : List F → (Fin n → F) → Fin n → F
  | [], _ => fun _ => 0
  | a :: p, x => fun i => a * x i + mv M (pv M p x) i

def ps : List F → F → F
  | [], _ => 0
  | b :: p, a => b + a * ps p a

theorem pv_congr {n : Nat} (M : Fin n → Fin n → F) :
    ∀ (p : List F) {x x' : Fin n → F}, (∀ i, x i = x' i) → ∀ i, pv M p x i = pv M p x' i
  | [], _, _, _ => fun _ => rfl
  | a :: p, x, x', h => fun i => by
    show a * x i + mv M (pv M p x) i = a * x' i + mv M (pv M p x') i
    rw [h i, mv_congr M (pv_congr M p h) i]

theorem pv_zero_of {n : Nat} (M : Fin n → Fin n → F) :
    ∀ (p : List F), (∀ k, coef p k = 0) → ∀ (x : Fin n → F) i, pv M p x i = 0
  | [], _, _, _ => rfl
  | a :: p, hp, x, i => by
    show a * x i + mv M (pv M p x) i = 0
    have ha : a = 0 := hp 0
    rw [ha, rzero_mul, CRing.zero_add, mv_congr M (fun j => pv_zero_of M p (fun k => hp (k+1)) x j) i, mv_zero]

theorem pv_peq {n : Nat} (M : Fin n → Fin n → F) :
    ∀ (p q : List F), PEq p q → ∀ (x : Fin n → F) i, pv M p x i = pv M q x i
  | [], q, h, x, i => (pv_zero_of M q (fun k => (h k).symm.trans (coef_nil k)) x i).symm
  | a :: p, [], h, x, i => pv_zero_of M (a :: p) (fun k => (h k).trans (coef_nil k)) x i
  | a :: p, b :: q, h, x, i => by
    show a * x i + mv M (pv M p x) i = b * x i + mv M (pv M q x) i
    have ha : a = b := h 0
    rw [ha, mv_congr M (fun j => pv_peq M p q (fun k => h (k+1)) x j) i]

theorem pv_padd {n : Nat} (M : Fin n → Fin n → F) :
    ∀ (p q : List F) (x : Fin n → F) i, pv M (padd p q) x i = pv M p x i + pv M q x i
  | [], q, x, i => by show pv M q x i = 0 + pv M q x i; rw [CRing.zero_add]
  | a :: p, [], x, i => by show pv M (a :: p) x i = pv M (a :: p) x i + 0; rw [radd_zero]
  | a :: p, b :: q, x, i => by
    show (a + b) * x i + mv M (pv M (padd p q) x) i = (a * x i + mv M (pv M p x) i) + (b * x i + mv M (pv M q x) i)
    rw [mv_congr M (fun j => pv_padd M p q x j) i, mv_add]
    ring

theorem pv_psm {n : Nat} (M : Fin n → Fin n → F) (c : F) :
    ∀ (p : List F) (x : Fin n → F) i, pv M (psm c p) x i = c * pv M p x i
  | [], x, i => by show (0 : F) = c * 0; rw [rmul_zero]
  | a :: p, x, i => by
    show c * a * x i + mv M (pv M (psm c p) x) i = c * (a * x i + mv M (pv M p x) i)
    rw [mv_congr M (fun j => pv_psm M c p x j) i, mv_smul]
    ring

theorem pv_mv {n : Nat} (M : Fin n → Fin n → F) :
    ∀ (p : List F) (x : Fin n → F) i, pv M p (mv M x) i = mv M (pv M p x) i
  | [], x, i => by show (0 : F) = mv M (fun _ => 0) i; rw [mv_zero]
  | a :: p, x, i => by
    show a * mv M x i + mv M (pv M p (mv M x)) i = mv M (fun j => a * x j + mv M (pv M p x) j) i
    rw [mv_add, mv_smul, mv_congr M (fun j => pv_mv M p x j) i]

theorem pv_pmul {n : Nat} (M : Fin n → Fin n → F) :
    ∀ (p q : List F) (x : Fin n → F) i, pv M (pmul p q) x i = pv M p (pv M q x) i
  | [], _, _, _ => rfl
  | a :: p, q, x, i => by
    show pv M (padd (psm a q) (0 :: pmul p q)) x i = a * pv M q x i + mv M (pv M p (pv M q x)) i
    rw [pv_padd, pv_psm]
    show a * pv M q x i + (0 * x i + mv M (pv M (pmul p q) x) i) = _
    rw [mv_congr M (fun j => pv_pmul M p q x j) i, rzero_mul, CRing.zero_add]

theorem pv_pw {n : Nat} (M : Fin n → Fin n → F) (p : List F) (x : Fin n → F) :
    ∀ (a : Nat) i, pv M p (pw M a x) i = pw M a (pv M p x) i
  | 0, _ => rfl
  | a+1, i => by
    show pv M p (mv M (pw M a x)) i = mv M (pw M a (pv M p x)) i
    rw [pv_mv, mv_congr M (fun j => pv_pw M p x a j) i]

theorem isLin_pv {n : Nat} (M : Fin n → Fin n → F) : ∀ (p : List F), IsLin (pv M p)
  | [] => ⟨fun _ _ _ _ => rfl, fun _ c _ _ => (sum_eq_zero (fun _ => rmul_zero _)).symm⟩
  | a :: p => by
    have hp := isLin_pv M p
    refine ⟨fun x x' h i => pv_congr M (a :: p) h i, fun J c b i => ?_⟩
    show a * lc c b i + mv M (pv M p (lc c b)) i = ∑ t, c t * (a * b t i + mv M (pv M p (b t)) i)
    rw [mv_congr M (fun j => hp.lin J c b j) i, mv_lin]
    show a * (∑ t, c t * b t i) + ∑ t, c t * mv M (pv M p (b t)) i = _
    rw [← sum_mul_left, ← sum_add]
    exact sum_congr (fun t => by ring)

theorem ps_zero_of : ∀ (p : List F), (∀ k, coef p k = 0) → ∀ a : F, ps p a = 0
  | [], _, _ => rfl
  | b :: p, hp, a => by
    show b + a * ps p a = 0
    have hb : b = 0 := hp 0
    rw [hb, ps_zero_of p (fun k => hp (k+1)) a, rmul_zero, CRing.zero_add]

theorem ps_peq : ∀ (p q : List F), PEq p q → ∀ a : F, ps p a = ps q a
  | [], q, h, a => (ps_zero_of q (fun k => (h k).symm.trans (coef_nil k)) a).symm
  | b :: p, [], h, a => ps_zero_of (b :: p) (fun k => (h k).trans (coef_nil k)) a
  | b :: p, c :: q, h, a => by
    show b + a * ps p a = c + a * ps q a
    have hb : b = c := h 0
    rw [hb, ps_peq p q (fun k => h (k+1)) a]

theorem ps_padd : ∀ (p q : List F) (a : F), ps (padd p q) a = ps p a + ps q a
  | [], q, a => by show ps q a = 0 + ps q a; rw [CRing.zero_add]
  | b :: p, [], a => by show ps (b :: p) a = ps (b :: p) a + 0; rw [radd_zero]
  | b :: p, c :: q, a => by
    show (b + c) + a * ps (padd p q) a = (b + a * ps p a) + (c + a * ps q a)
    rw [ps_padd p q a]
    ring

theorem ps_psm (c : F) : ∀ (p : List F) (a : F), ps (psm c p) a = c * ps p a
  | [], a => by show (0 : F) = c * 0; rw [rmul_zero]
  | b :: p, a => by
    show c * b + a * ps (psm c p) a = c * (b + a * ps p a)
    rw [ps_psm c p a]
    ring

theorem ps_pmul : ∀ (p q : List F) (a : F), ps (pmul p q) a = ps p a * ps q a
  | [], q, a => by show (0 : F) = 0 * ps q a; rw [rzero_mul]
  | b :: p, q, a => by
    show ps (padd (psm b q) (0 :: pmul p q)) a = (b + a * ps p a) * ps q a
    rw [ps_padd, ps_psm]
    show b * ps q a + (0 + a * ps (pmul p q) a) = _
    rw [ps_pmul p q a]
    ring

def mlist : {d : Nat} → (Fin d → F) → List F
  | 0, _ => [1]
  | _+1, h => h fz :: mlist (fun t => h t.succ)

theorem mlist_deg : ∀ {d : Nat} (h : Fin d → F), DegLT (mlist h) (d+1)
  | 0, _ => fun k hk => by
    cases k with
    | zero => exact absurd hk (Nat.not_succ_le_zero 0)
    | succ k => exact coef_nil k
  | d+1, h => fun k hk => by
    cases k with
    | zero => exact absurd hk (Nat.not_succ_le_zero _)
    | succ k => exact mlist_deg (fun t : Fin d => h t.succ) k (Nat.le_of_succ_le_succ hk)

theorem mlist_top : ∀ {d : Nat} (h : Fin d → F), coef (mlist h) d = 1
  | 0, _ => rfl
  | d+1, h => mlist_top (fun t : Fin d => h t.succ)

theorem mlist_coef : ∀ {d : Nat} (h : Fin d → F) (l : Fin d), coef (mlist h) l.val = h l
  | 0, _, l => l.elim0
  | _+1, _, ⟨0, _⟩ => rfl
  | d+1, h, ⟨j+1, hj⟩ => mlist_coef (fun t : Fin d => h t.succ) ⟨j, Nat.lt_of_succ_lt_succ hj⟩

theorem peq_mlist_of {f : List F} {D : Nat} (hf : DegLT f (D+1)) (hfm : coef f D = 1) :
    PEq f (mlist (fun l : Fin D => coef f l.val)) := by
  intro k
  cases Nat.lt_or_ge k D with
  | inl hk => exact (mlist_coef (fun l : Fin D => coef f l.val) ⟨k, hk⟩).symm
  | inr hk =>
    cases Nat.lt_or_ge D k with
    | inl hlt => rw [hf k hlt, mlist_deg _ k hlt]
    | inr hge =>
      rw [Nat.le_antisymm hge hk, hfm, mlist_top]

theorem pe_succ {n d : Nat} (M : Fin n → Fin n → F) (h : Fin (d+1) → F) (x : Fin n → F) (i : Fin n) :
    pe M h x i = h fz * x i + mv M (pe M (fun t => h t.succ) x) i := by
  show pw M (d+1) x i + ∑ l, h l * pw M l.val x i
    = h fz * x i + mv M (fun j => pw M d x j + ∑ l, h l.succ * pw M l.val x j) i
  rw [mv_add, mv_lin M (fun t : Fin d => h t.succ) (fun t => pw M t.val x) i, sum_succ]
  show mv M (pw M d x) i + (h fz * x i + ∑ l, h l.succ * mv M (pw M l.val x) i)
    = h fz * x i + (mv M (pw M d x) i + ∑ t, h t.succ * mv M (pw M t.val x) i)
  ring

theorem pe_mlist {n : Nat} (M : Fin n → Fin n → F) :
    ∀ {d : Nat} (h : Fin d → F) (x : Fin n → F) (i : Fin n), pe M h x i = pv M (mlist h) x i
  | 0, _, x, i => by
    show x i + 0 = 1 * x i + mv M (fun _ => 0) i
    rw [mv_zero]
    ring
  | d+1, h, x, i => by
    rw [pe_succ]
    show _ = h fz * x i + mv M (pv M (mlist (fun t : Fin d => h t.succ)) x) i
    rw [mv_congr M (fun j => (pe_mlist M (fun t : Fin d => h t.succ) x j).symm) i]

theorem peval_mlist : ∀ {d : Nat} (h : Fin d → F) (a : F), peval h a = ps (mlist h) a
  | 0, _, a => by
    show (1 : F) + 0 = 1 + a * 0
    ring
  | d+1, h, a => by
    show a * fpw a d + (h fz * 1 + ∑ l, h l.succ * (a * fpw a l.val))
      = h fz + a * ps (mlist (fun t : Fin d => h t.succ)) a
    rw [← peval_mlist (fun t : Fin d => h t.succ) a]
    show _ = h fz + a * (fpw a d + ∑ l, h l.succ * fpw a l.val)
    rw [sum_congr (fun l : Fin d => rmul_left_comm (h l.succ) a (fpw a l.val)), sum_mul_left]
    ring

def lin1 (a : F) : List F := mlist (fun _ : Fin 1 => -a)

def plin : {D : Nat} → (Fin D → F) → List F
  | 0, _ => [1]
  | _+1, e => pmul (lin1 (e fz)) (plin (fun t => e t.succ))

def SFSplit (f : List F) (D : Nat) : Prop :=
  ∃ e : Fin D → F, (∀ s t, e s = e t → s = t) ∧ PEq f (plin e)

theorem ps_lin1 (b a : F) : ps (lin1 b) a = a - b := by
  show -b + a * (1 + a * 0) = a - b
  ring

theorem pv_lin1 {n : Nat} (M : Fin n → Fin n → F) (b : F) (x : Fin n → F) (i : Fin n) :
    pv M (lin1 b) x i = mv M x i - b * x i := by
  have e1 : ∀ j, pv M [1] x j = x j := fun j => by
    show 1 * x j + mv M (fun _ => 0) j = x j
    rw [mv_zero]
    ring
  show -b * x i + mv M (pv M [1] x) i = mv M x i - b * x i
  rw [mv_congr M e1 i]
  ring

theorem ps_plin_root : ∀ {D : Nat} (e : Fin D → F) (t : Fin D), ps (plin e) (e t) = 0
  | 0, _, t => t.elim0
  | _+1, e, t => by
    show ps (pmul (lin1 (e fz)) (plin (fun t => e t.succ))) (e t) = 0
    rw [ps_pmul, ps_lin1]
    cases fin_cases0 t with
    | inl h => rw [h, rsub_self, rzero_mul]
    | inr h =>
      obtain ⟨j, hj⟩ := h
      rw [hj, ps_plin_root (fun t => e t.succ) j, rmul_zero]

theorem coef_one_mul (X : List F) (k : Nat) : coef (pmul [1] X) k = coef X k := by
  rw [coef_pmul_cons, CRing.one_mul]
  cases k with
  | zero => exact radd_zero _
  | succ k => show coef X (k+1) + coef [] k = _; rw [coef_nil, radd_zero]

theorem coef_lin1_mul (a : F) (X : List F) (k : Nat) :
    coef (pmul (lin1 a) X) k = -a * coef X k + coef ((0 : F) :: X) k := by
  show coef (pmul ((-a) :: [1]) X) k = _
  rw [coef_pmul_cons]
  cases k with
  | zero => rfl
  | succ k => show -a * coef X (k+1) + coef (pmul [1] X) k = -a * coef X (k+1) + coef X k; rw [coef_one_mul]

def sdiv (a : F) : List F → List F
  | [] => []
  | _ :: p => ps p a :: sdiv a p

theorem coef_single (r : F) (k : Nat) : coef [r] (k+1) = 0 := coef_nil k

theorem sdiv_spec (a : F) : ∀ (f : List F), PEq f (padd (pmul (lin1 a) (sdiv a f)) [ps f a])
  | [] => fun k => by
    show coef [] k = coef (padd (pmul (lin1 a) []) [0]) k
    rw [coef_padd, coef_lin1_mul, coef_nil, rmul_zero, CRing.zero_add]
    cases k with
    | zero => show (0 : F) = 0 + 0; rw [radd_zero]
    | succ k => exact (radd_zero (0 : F)).symm
  | b :: p => fun k => by
    have ih := sdiv_spec a p
    rw [coef_padd, coef_lin1_mul]
    cases k with
    | zero =>
      show b = -a * ps p a + 0 + (b + a * ps p a)
      ring
    | succ k =>
      rw [coef_single, radd_zero]
      show coef p k = -a * coef (sdiv a p) k + coef (ps p a :: sdiv a p) k
      rw [ih k, coef_padd, coef_lin1_mul]
      cases k with
      | zero =>
        show -a * coef (sdiv a p) 0 + 0 + ps p a = -a * coef (sdiv a p) 0 + ps p a
        rw [radd_zero]
      | succ k =>
        rw [coef_single, radd_zero]
        rfl

theorem sdiv_root {a : F} {f : List F} (h : ps f a = 0) : PEq f (pmul (lin1 a) (sdiv a f)) := by
  intro k
  rw [sdiv_spec a f k, coef_padd, h]
  cases k with
  | zero => exact radd_zero _
  | succ k => rw [coef_single, radd_zero]

theorem lin1_deg (a : F) : DegLT (lin1 a) (1+1) := mlist_deg _
theorem lin1_top (a : F) : coef (lin1 a) 1 = 1 := mlist_top _

theorem witness : ∀ (D : Nat) (f : List F), DegLT f (D+1) → coef f D = 1 → ¬ SFSplit f D →
    (∀ a : F, PDvd (pmul (lin1 a) (lin1 a)) f → False) →
    (∀ (e : Nat) (h : Fin e → F), 0 < e → (∀ a, peval h a ≠ 0) → PDvd (mlist h) f → False) → False
  | 0, f, hf, hfm, hns, _, _ => by
    apply hns
    refine ⟨fun t => t.elim0, fun s _ _ => s.elim0, fun k => ?_⟩
    cases k with
    | zero => exact hfm
    | succ k => exact (hf (k+1) (Nat.succ_le_succ (Nat.zero_le k))).trans (coef_nil k).symm
  | D+1, f, hf, hfm, hns, hJ, hR => by
    have hfl := peq_mlist_of hf hfm
    refine hR (D+1) (fun l => coef f l.val) (Nat.succ_pos D) (fun a ha => ?_)
      ⟨[1], fun k => (hfl k).trans ((pmul_comm [1] _ k).symm.trans (coef_one_mul _ k)).symm⟩
    have hfa : ps f a = 0 := (ps_peq f _ hfl a).trans ((peval_mlist _ a).symm.trans ha)
    have hfg : PEq f (pmul (lin1 a) (sdiv a f)) := sdiv_root hfa
    obtain ⟨D', hg, hgm, hDD⟩ := cofactor_deg (lin1_deg a) (lin1_top a) hf hfm hfg
    have hD : D' = D := by
      have h3 : D' + 1 = D + 1 := (Nat.add_comm D' 1).trans hDD
      exact nadd_right_cancel h3
    rw [hD] at hg hgm
    have hgf : PDvd (sdiv a f) f := pdvd_mul_right (lin1 a) hfg
    cases fzero_em (ps (sdiv a f) a) with
    | inl hga =>
      apply hJ a
      have hgg := sdiv_root hga
      exact ⟨sdiv a (sdiv a f), peq_trans hfg (peq_trans (pmul_peq_right hgg (lin1 a))
        (peq_symm (pmul_assoc (lin1 a) (sdiv a (sdiv a f)) (lin1 a))))⟩
    | inr hga =>
      refine witness D (sdiv a f) hg hgm ?_ (fun b hb => hJ b (pdvd_trans hb hgf))
        (fun e h he hr hd => hR e h he hr (pdvd_trans hd hgf))
      intro hsp
      obtain ⟨e, he, hge⟩ := hsp
      apply hns
      refine ⟨fcons a e, ?_, peq_trans hfg (pmul_peq_right hge (lin1 a))⟩
      have hne : ∀ j, a = e j → False := fun j hj => by
        apply hga
        rw [ps_peq _ _ hge a, hj]
        exact ps_plin_root e j
      intro s t hst
      cases fin_cases0 s with
      | inl hs =>
        cases fin_cases0 t with
        | inl ht => rw [hs, ht]
        | inr ht =>
          obtain ⟨j, hj⟩ := ht
          rw [hs, hj, fcons_zero, fcons_succ] at hst
          exact absurd hst (hne j)
      | inr hs =>
        obtain ⟨i, hi⟩ := hs
        cases fin_cases0 t with
        | inl ht =>
          rw [hi, ht, fcons_zero, fcons_succ] at hst
          exact absurd hst.symm (hne i)
        | inr ht =>
          obtain ⟨j, hj⟩ := ht
          rw [hi, hj, fcons_succ, fcons_succ] at hst
          rw [hi, hj, he i j hst]

end
end LocalAlgebraRank.CyclicKit
