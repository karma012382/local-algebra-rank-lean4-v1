import LocalAlgebraRank.PencilKit.Kry

/-!
# `LocalAlgebraRank.PencilKit.Pencil`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.PencilKit
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [FieldOps F] [Fld F]

def pencil {n : Nat} (M : Fin n → Fin n → F) : Fin n → Fin n → Fin 2 → F :=
  fun i j k => if k.val = 0 then idM n i j else M i j

theorem pencil_slices {n r : Nat} {M : Fin n → Fin n → F} {u v : Fin r → Fin n → F}
    {w : Fin r → Fin 2 → F} (hd : Decomp (bil (pencil M)) u v w) :
    (∀ i j, idM n i j = ∑ t, u t i * v t j * w t ⟨0, by decide⟩) ∧
      (∀ i j, M i j = ∑ t, u t i * v t j * w t ⟨1, by decide⟩) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have h := slice_of_decomp hd i j ⟨0, by decide⟩
    rw [show pencil M i j ⟨0, by decide⟩ = idM n i j from ite_eq_left rfl] at h
    exact h
  · have h := slice_of_decomp hd i j ⟨1, by decide⟩
    rw [show pencil M i j ⟨1, by decide⟩ = M i j from ite_eq_right (by decide)] at h
    exact h

def yEv {r : Nat} (e : Fin r → F) (c : Nat → F) (y0 : Fin r → F) : Nat → Fin r → F
  | 0 => y0
  | j+1 => fun t => (e t - c j) * yEv e c y0 j t

theorem yEv_zero {r : Nat} (e : Fin r → F) (c : Nat → F) (y0 : Fin r → F) (t : Fin r) :
    ∀ K, (∃ i, i < K ∧ c i = e t) → yEv e c y0 K t = 0
  | 0, ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)
  | K+1, ⟨i, hi, hc⟩ => by
    show (e t - c K) * yEv e c y0 K t = 0
    cases Nat.lt_or_ge i K with
    | inl h => rw [yEv_zero e c y0 t K ⟨i, h, hc⟩, rmul_zero]
    | inr h =>
      have hiK : i = K := Nat.le_antisymm (Nat.le_of_lt_succ hi) h
      rw [← hiK, hc, rsub_self, rzero_mul]

theorem pencil_step {n r : Nat} (M : Fin n → Fin n → F) (u v : Fin r → Fin n → F) (α μ : Fin r → F)
    (hM : ∀ x i, mv M x i = act μ u v x i) (y : Fin r → F) (w : Fin n → F) (cj : F) (i : Fin n) :
    Lf (uhat α u) (fun t => (hatc μ α t - cj) * y t) i - (mv M w i - cj * w i)
      = (Lf (uhat α u) (dg (hatc μ α) (Qf (uhat α u) v y)) i
          + (-1) * act (resc μ α) u v (Lf (uhat α u) y) i)
        + (mv M (fun k => Lf (uhat α u) y k - w k) i - cj * (Lf (uhat α u) y i - w i)) := by
  have e1 : mv M (fun k => Lf (uhat α u) y k - w k) i = mv M (Lf (uhat α u) y) i - mv M w i :=
    mv_sub M _ _ i
  have e2 : mv M (Lf (uhat α u) y) i
      = Lf (uhat α u) (dg (hatc μ α) (Rf v (Lf (uhat α u) y))) i + act (resc μ α) u v (Lf (uhat α u) y) i :=
    (hM _ i).trans (act_split α μ u v _ i)
  have e3 : Lf (uhat α u) (dg (hatc μ α) (Rf v (Lf (uhat α u) y))) i
      = Lf (uhat α u) (dg (hatc μ α) y) i - Lf (uhat α u) (dg (hatc μ α) (Qf (uhat α u) v y)) i := by
    show ∑ t, hatc μ α t * dot (v t) (Lf (uhat α u) y) * uhat α u t i
      = ∑ t, hatc μ α t * y t * uhat α u t i
        - ∑ t, hatc μ α t * (y t - dot (v t) (Lf (uhat α u) y)) * uhat α u t i
    rw [← sum_sub]
    exact sum_congr (fun t => by ring)
  have e4 : Lf (uhat α u) (fun t => (hatc μ α t - cj) * y t) i
      = Lf (uhat α u) (dg (hatc μ α) y) i - cj * Lf (uhat α u) y i := by
    show ∑ t, (hatc μ α t - cj) * y t * uhat α u t i
      = ∑ t, hatc μ α t * y t * uhat α u t i - cj * ∑ t, y t * uhat α u t i
    rw [← sum_mul_left, ← sum_sub]
    exact sum_congr (fun t => by ring)
  rw [e1, e2, e3, e4]
  ring

theorem pencil_core {n r : Nat} (M : Fin n → Fin n → F) (u v : Fin r → Fin n → F) (α μ : Fin r → F)
    (hI : ∀ x i, x i = act α u v x i) (hM : ∀ x i, mv M x i = act μ u v x i) :
    ∃ (e : Fin r → F) (z : Fin r → Fin n → F) (J : Fin r → Bool), cnt J + n ≤ r ∧
      ∀ (K : Nat) (c : Nat → F), (∀ t, ∃ i, i < K ∧ c i = e t) → ∀ x, KryM M z J K (nwt M c K x) := by
  obtain ⟨σ, a, hσ, hdual, _, hJ⟩ := norm_info hI
  refine ⟨hatc μ α, gen2 α μ u σ a, fun s => !img σ s, cnt_not_img σ hσ, fun K c hc x => ?_⟩
  have LDQ : ∀ (d c' : Fin r → F) (i : Fin n), Lf (uhat α u) (dg d (Qf (uhat α u) v c')) i
      = ∑ s, offI σ (Qf (uhat α u) v c') s * Lf (uhat α u) (dg d (phiV (uhat α u) σ a s)) i :=
    fun d c' i => Lf_dg_lc _ d _ _ _ (kerL (uhat α u) σ a hσ hdual _ (LQ_zero hI c')) i
  have hz1 : ∀ y : Fin r → F, InSpanM (gen2 α μ u σ a) (fun s => !img σ s)
      (fun i => Lf (uhat α u) (dg (hatc μ α) (Qf (uhat α u) v y)) i) := by
    intro y
    refine ⟨fun s => if α s = 0 then 0 else offI σ (Qf (uhat α u) v y) s, fun s hs => ?_, fun i => ?_⟩
    · show (if α s = 0 then 0 else offI σ (Qf (uhat α u) v y) s) = 0
      rw [ite_eq_right (hJ s hs)]
      show (if img σ s = true then 0 else _) = 0
      rw [ite_eq_left (not_false_img hs)]
    · show Lf (uhat α u) (dg (hatc μ α) (Qf (uhat α u) v y)) i = lc _ _ i
      rw [LDQ]
      refine sum_congr (fun s => ?_)
      show _ = (if α s = 0 then 0 else offI σ (Qf (uhat α u) v y) s) * gen2 α μ u σ a s i
      show _ = _ * (if α s = 0 then u s i else Lf (uhat α u) (dg (hatc μ α) (phiV (uhat α u) σ a s)) i)
      cases fzero_em (α s) with
      | inl h0 =>
        rw [ite_eq_left h0, ite_eq_left h0, Lf_phi_zero α u σ a _ h0 i]
        ring
      | inr h0 => rw [ite_eq_right h0, ite_eq_right h0]
  have hz2 : ∀ y : Fin n → F, InSpanM (gen2 α μ u σ a) (fun s => !img σ s)
      (fun i => act (resc μ α) u v y i) := by
    intro y
    refine ⟨fun s => if α s = 0 then resc μ α s * dot (v s) y else 0, fun s hs => ?_, fun i => ?_⟩
    · show (if α s = 0 then resc μ α s * dot (v s) y else 0) = 0
      exact ite_eq_right (hJ s hs)
    · show ∑ t, resc μ α t * dot (v t) y * u t i
        = ∑ s, (if α s = 0 then resc μ α s * dot (v s) y else 0) * gen2 α μ u σ a s i
      refine sum_congr (fun s => ?_)
      show _ = _ * (if α s = 0 then u s i else Lf (uhat α u) (dg (hatc μ α) (phiV (uhat α u) σ a s)) i)
      cases fzero_em (α s) with
      | inl h0 => rw [ite_eq_left h0, ite_eq_left h0]
      | inr h0 =>
        rw [ite_eq_right h0, ite_eq_right h0, resc_zero μ α h0]
        ring
  have step : ∀ j, KryM M (gen2 α μ u σ a) (fun s => !img σ s) j
      (fun i => Lf (uhat α u) (yEv (hatc μ α) c (Rf v x) j) i - nwt M c j x i) := by
    intro j
    induction j with
    | zero =>
      refine kry_congr (fun i => ?_) (kry_zero M _ _)
      show (0 : F) = Lf (uhat α u) (Rf v x) i - x i
      rw [← act_eq_Lf, ← hI x i, rsub_self]
    | succ j ih =>
      have hsum := kry_add (kry_add (kry_of_span M _ _ (hz1 (yEv (hatc μ α) c (Rf v x) j)))
        (kry_smul (-1) (kry_of_span M _ _ (hz2 (Lf (uhat α u) (yEv (hatc μ α) c (Rf v x) j))))))
        (kry_sub (kry_shift ih) (kry_succ (kry_smul (c j) ih)))
      refine kry_congr (fun i => ?_) hsum
      exact (pencil_step M u v α μ hM (yEv (hatc μ α) c (Rf v x) j) (nwt M c j x) (c j) i).symm
  have hL0 : ∀ i, Lf (uhat α u) (yEv (hatc μ α) c (Rf v x) K) i = 0 :=
    fun i => sum_eq_zero (fun t => by rw [yEv_zero _ c _ t K (hc t), rzero_mul])
  refine kry_congr (fun i => ?_) (kry_smul (-1) (step K))
  show (-1) * (Lf (uhat α u) (yEv (hatc μ α) c (Rf v x) K) i - nwt M c K x i) = nwt M c K x i
  rw [hL0 i]
  ring

theorem pencil_struct {n r : Nat} (M : Fin n → Fin n → F) (hR : BilinRankLE (bil (pencil M)) r) :
    ∃ (e : Fin r → F) (z : Fin r → Fin n → F) (J : Fin r → Bool), cnt J + n ≤ r ∧
      ∀ (K : Nat) (c : Nat → F), (∀ t, ∃ i, i < K ∧ c i = e t) → ∀ x, KryM M z J K (nwt M c K x) := by
  obtain ⟨u, v, w, hd⟩ := hR
  obtain ⟨hIs, hMs⟩ := pencil_slices hd
  exact pencil_core M u v _ _ (fun x i => (mv_id x i).symm.trans (mv_of_slice (idM n) u v _ hIs x i))
    (mv_of_slice M u v _ hMs)

theorem kry_count {n r m d K : Nat} (M : Fin n → Fin n → F) (z : Fin r → Fin n → F) (J : Fin r → Bool)
    (h : Fin d → F) {y : Fin m → Fin n → F} (hy : Indep y) (hK : ∀ l, KryM M z J K (y l))
    (hP : ∀ l i, pe M h (y l) i = 0) : m ≤ d * cnt J :=
  core_count (KryM M z J K) (KryM M z J d) (isLin_pe M h) ⟨_, kry_span M z J K⟩
    (fun _ hx => kry_div M z J h hx) (kry_span M z J d) hy hK hP

theorem count_arith {m d c n r : Nat} (h1 : m ≤ d * c) (h2 : c + n ≤ r) : m + d * n ≤ d * r := by
  have h3 : d * (c + n) ≤ d * r := Nat.mul_le_mul_left d h2
  rw [Nat.mul_add] at h3
  lin [m, d * c, d * n, d * r] using h1, h3

theorem pencil_count {n r : Nat} (M : Fin n → Fin n → F) (hR : BilinRankLE (bil (pencil M)) r) :
    ∃ e : Fin r → F, ∀ (K : Nat) (c : Nat → F), (∀ t, ∃ i, i < K ∧ c i = e t) →
      ∀ {m d : Nat} (h : Fin d → F) (y : Fin m → Fin n → F), Indep y →
        (∀ l, ∃ x : Fin n → F, ∀ i, y l i = nwt M c K x i) → (∀ l i, pe M h (y l) i = 0) →
        m + d * n ≤ d * r := by
  obtain ⟨e, z, J, hJ, hk⟩ := pencil_struct M hR
  refine ⟨e, fun K c hc m d h y hy hyx hP => count_arith (kry_count (K := K) M z J h hy (fun l => ?_) hP) hJ⟩
  obtain ⟨x, hx⟩ := hyx l
  exact kry_congr (fun i => (hx i).symm) (hk K c hc x)

def jseq {r : Nat} (e : Fin r → F) (lam : F) : Nat → F
  | 0 => lam
  | i+1 => if h : i < r then (if e ⟨i, h⟩ - lam = 0 then lam + 1 else e ⟨i, h⟩) else lam + 1

theorem jseq_ne {r : Nat} (e : Fin r → F) (lam : F) (i : Nat) : jseq e lam (i+1) ≠ lam := by
  have h1 : lam + 1 ≠ lam := fun h => Fld.one_ne_zero (by
    have h2 : (lam + 1) - lam = lam - lam := by rw [h]
    rw [rsub_self] at h2
    rw [← h2]; ring)
  show (if h : i < r then (if e ⟨i, h⟩ - lam = 0 then lam + 1 else e ⟨i, h⟩) else lam + 1) ≠ lam
  cases Nat.lt_or_ge i r with
  | inl h =>
    rw [dite_eq_left h]
    cases fzero_em (e ⟨i, h⟩ - lam) with
    | inl e1 => rw [ite_eq_left e1]; exact h1
    | inr e1 =>
      rw [ite_eq_right e1]
      intro e2
      rw [e2, rsub_self] at e1
      exact e1 rfl
  | inr h =>
    rw [dite_eq_right (fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le e h))]
    exact h1

theorem jseq_cover {r : Nat} (e : Fin r → F) (lam : F) (t : Fin r) :
    ∃ i, i < r + 1 ∧ jseq e lam i = e t := by
  cases fzero_em (e t - lam) with
  | inl e1 => exact ⟨0, Nat.succ_pos r, (req_of_sub_zero e1).symm⟩
  | inr e1 =>
    refine ⟨t.val + 1, Nat.succ_lt_succ t.isLt, ?_⟩
    show (if h : t.val < r then (if e ⟨t.val, h⟩ - lam = 0 then lam + 1 else e ⟨t.val, h⟩) else lam + 1) = e t
    rw [dite_eq_left t.isLt]
    exact ite_eq_right e1

def kap (c : Nat → F) (lam : F) : Nat → F
  | 0 => 1
  | j+1 => (lam - c (j+1)) * kap c lam j

theorem pencil_jordan {n r m : Nat} (M : Fin n → Fin n → F) (hR : BilinRankLE (bil (pencil M)) r)
    (lam : F) (x y : Fin m → Fin n → F) (hxy : ∀ l i, y l i = mv M (x l) i - lam * x l i)
    (hy0 : ∀ l i, mv M (y l) i = lam * y l i) (hind : Indep y) : n + m ≤ r := by
  obtain ⟨e, z, J, hJ, hk⟩ := pencil_struct M hR
  have hnw : ∀ l j i, nwt M (jseq e lam) (j+1) (x l) i = kap (jseq e lam) lam j * y l i := by
    intro l j
    induction j with
    | zero =>
      intro i
      show mv M (x l) i - lam * x l i = 1 * y l i
      rw [CRing.one_mul, hxy l i]
    | succ j ih =>
      intro i
      show mv M (nwt M (jseq e lam) (j+1) (x l)) i - jseq e lam (j+1) * nwt M (jseq e lam) (j+1) (x l) i
        = (lam - jseq e lam (j+1)) * kap (jseq e lam) lam j * y l i
      rw [mv_congr M ih i, mv_smul, hy0 l i, ih i]
      ring
  have hkap : ∀ j, kap (jseq e lam) lam j ≠ 0 := by
    intro j
    induction j with
    | zero => exact Fld.one_ne_zero
    | succ j ih => exact fmul_ne_zero (fsub_ne_zero (fun h => jseq_ne e lam j h.symm)) ih
  have hyK : ∀ l, KryM M z J (r+1) (y l) := by
    intro l
    have h1 := kry_smul (FieldOps.inv (kap (jseq e lam) lam r)) (hk (r+1) (jseq e lam) (jseq_cover e lam) (x l))
    refine kry_congr (fun i => ?_) h1
    show FieldOps.inv (kap (jseq e lam) lam r) * nwt M (jseq e lam) (r+1) (x l) i = y l i
    rw [hnw l r i, ← CRing.mul_assoc, finv_mul (hkap r), CRing.one_mul]
  have hP : ∀ l i, pe M (fun _ : Fin 1 => -lam) (y l) i = 0 := by
    intro l i
    show mv M (y l) i + ((-lam) * y l i + 0) = 0
    rw [hy0 l i]
    ring
  have h1 := kry_count M z J (fun _ : Fin 1 => -lam) hind hyK hP
  rw [Nat.one_mul] at h1
  lin [n, m, r, cnt J] using h1, hJ

def cseq {r : Nat} (e : Fin r → F) (i : Nat) : F := if h : i < r then e ⟨i, h⟩ else 0

theorem cseq_cover {r : Nat} (e : Fin r → F) (t : Fin r) : ∃ i, i < r ∧ cseq e i = e t :=
  ⟨t.val, t.isLt, dite_eq_left t.isLt⟩

theorem nwt_inj_ker {n d : Nat} (M : Fin n → Fin n → F) (h : Fin d → F) (hroot : ∀ a : F, peval h a ≠ 0)
    (c : Nat → F) : ∀ (K : Nat) (w : Fin n → F), (∀ i, pe M h w i = 0) → (∀ i, nwt M c K w i = 0) →
      ∀ i, w i = 0
  | 0, _, _, h0 => h0
  | K+1, w, hw, h0 => by
    apply nwt_inj_ker M h hroot c K w hw
    have hpe : ∀ i, pe M h (nwt M c K w) i = 0 := fun i => by
      rw [nwt_pe_comm M h c K w i, nwt_congr M c K hw i]
      exact isLin_zero (isLin_nwt M c K) i
    have heig : ∀ i, mv M (nwt M c K w) i = c K * nwt M c K w i := fun i => by
      have e1 : mv M (nwt M c K w) i - c K * nwt M c K w i = 0 := h0 i
      exact req_of_sub_zero e1
    intro i
    have e2 := pe_eigen M h heig i
    rw [hpe i] at e2
    cases fmul_eq_zero e2.symm with
    | inl e => exact absurd e (hroot (c K))
    | inr e => exact e

theorem pencil_rootless {n r m d : Nat} (M : Fin n → Fin n → F) (hR : BilinRankLE (bil (pencil M)) r)
    (h : Fin d → F) (hroot : ∀ a : F, peval h a ≠ 0) (y : Fin m → Fin n → F) (hind : Indep y)
    (hP : ∀ l i, pe M h (y l) i = 0) : m + d * n ≤ d * r := by
  obtain ⟨e, z, J, hJ, hk⟩ := pencil_struct M hR
  refine count_arith (kry_count M z J h (y := fun l => nwt M (cseq e) r (y l)) ?_
    (fun l => hk r (cseq e) (cseq_cover e) (y l)) ?_) hJ
  · intro b hb
    apply hind b
    have h1 : ∀ i, nwt M (cseq e) r (lc b y) i = 0 := fun i => by
      rw [nwt_lc M (cseq e) r b y i]
      exact hb i
    have h2 : ∀ i, pe M h (lc b y) i = 0 := fun i => by
      rw [(isLin_pe M h).lin]
      exact sum_eq_zero (fun l => by rw [hP l i, rmul_zero])
    exact nwt_inj_ker M h hroot (cseq e) r (lc b y) h2 h1
  · intro l i
    rw [nwt_pe_comm M h (cseq e) r (y l) i, nwt_congr M (cseq e) r (hP l) i]
    exact isLin_zero (isLin_nwt M (cseq e) r) i

def comp {n : Nat} (f : Fin n → F) : Fin n → Fin n → F :=
  fun i j => (if i.val = j.val + 1 then 1 else 0) - (if j.val + 1 = n then f i else 0)

theorem comp_mon {n' : Nat} (f : Fin (n'+1) → F) (c : Nat → F) :
    ∀ (K : Nat) (hK : K < n' + 1), (∀ i : Fin (n'+1), K < i.val → nwt (comp f) c K (ev fz) i = 0) ∧
      nwt (comp f) c K (ev fz) ⟨K, hK⟩ = 1
  | 0, h0 => by
    refine ⟨fun i hi => ?_, ?_⟩
    · show (if i = fz then (1 : F) else 0) = 0
      exact ite_eq_right (fun e => by rw [e] at hi; exact Nat.lt_irrefl 0 hi)
    · show (if (⟨0, h0⟩ : Fin (n'+1)) = fz then (1 : F) else 0) = 1
      exact ite_eq_left rfl
  | K+1, hK => by
    obtain ⟨hA, hB⟩ := comp_mon f c K (Nat.lt_trans (Nat.lt_succ_self K) hK)
    have hCw : ∀ i : Fin (n'+1), mv (comp f) (nwt (comp f) c K (ev fz)) i
        = ∑ j, (if i.val = j.val + 1 then (1 : F) else 0) * nwt (comp f) c K (ev fz) j := by
      intro i
      show ∑ j, ((if i.val = j.val + 1 then (1 : F) else 0) - (if j.val + 1 = n' + 1 then f i else 0))
          * nwt (comp f) c K (ev fz) j = _
      refine sum_congr (fun j => ?_)
      have h2 : (if j.val + 1 = n' + 1 then f i else 0) * nwt (comp f) c K (ev fz) j = 0 := by
        by_cases e : j.val + 1 = n' + 1
        · have hj : K < j.val := by
            have := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hK (Nat.le_of_eq e.symm))
            exact this
          rw [hA j hj, rmul_zero]
        · rw [ite_eq_right e, rzero_mul]
      have e3 : ((if i.val = j.val + 1 then (1 : F) else 0) - (if j.val + 1 = n' + 1 then f i else 0))
          * nwt (comp f) c K (ev fz) j
          = (if i.val = j.val + 1 then (1 : F) else 0) * nwt (comp f) c K (ev fz) j
            - (if j.val + 1 = n' + 1 then f i else 0) * nwt (comp f) c K (ev fz) j := by ring
      rw [e3, h2]
      ring
    refine ⟨fun i hi => ?_, ?_⟩
    · show mv (comp f) (nwt (comp f) c K (ev fz)) i - c K * nwt (comp f) c K (ev fz) i = 0
      rw [hCw i, hA i (Nat.lt_trans (Nat.lt_succ_self K) hi)]
      have h0 : ∑ j, (if i.val = j.val + 1 then (1 : F) else 0) * nwt (comp f) c K (ev fz) j = 0 := by
        refine sum_eq_zero (fun j => ?_)
        by_cases e : i.val = j.val + 1
        · have hj : K < j.val := by
            rw [e] at hi
            exact Nat.lt_of_succ_lt_succ hi
          rw [hA j hj, rmul_zero]
        · rw [ite_eq_right e, rzero_mul]
      rw [h0]
      ring
    · show mv (comp f) (nwt (comp f) c K (ev fz)) ⟨K+1, hK⟩
          - c K * nwt (comp f) c K (ev fz) ⟨K+1, hK⟩ = 1
      rw [hCw, hA ⟨K+1, hK⟩ (Nat.lt_succ_self K)]
      have hK' : K < n' + 1 := Nat.lt_trans (Nat.lt_succ_self K) hK
      have h0 : ∑ j, (if (⟨K+1, hK⟩ : Fin (n'+1)).val = j.val + 1 then (1 : F) else 0)
          * nwt (comp f) c K (ev fz) j = 1 := by
        refine (sum_single ⟨K, hK'⟩ _ (fun j hj => ?_)).trans ?_
        · have hv : ¬ ((⟨K+1, hK⟩ : Fin (n'+1)).val = j.val + 1) := fun e =>
            hj (Fin.ext (Nat.succ.inj e).symm)
          rw [ite_eq_right hv, rzero_mul]
        · show (if K + 1 = K + 1 then (1 : F) else 0) * nwt (comp f) c K (ev fz) ⟨K, hK'⟩ = 1
          rw [ite_eq_left rfl, CRing.one_mul]
          exact hB
      rw [h0]
      ring

theorem comp_col {n' : Nat} (f : Fin (n'+1) → F) (lam : F) (j : Fin (n'+1)) :
    ∑ i, fpw lam i.val * comp f i j = lam * fpw lam j.val - (if j.val = n' then peval f lam else 0) := by
  have e1 : ∀ i : Fin (n'+1), fpw lam i.val * comp f i j
      = fpw lam i.val * (if i.val = j.val + 1 then 1 else 0)
        - fpw lam i.val * (if j.val + 1 = n' + 1 then f i else 0) := fun i => mul_sub' _ _ _
  rw [sum_congr e1, sum_sub]
  cases Nat.lt_or_ge j.val n' with
  | inl hj =>
    have hne : ¬ (j.val + 1 = n' + 1) := fun e => Nat.lt_irrefl _ (by rw [Nat.succ.inj e] at hj; exact hj)
    have hne' : ¬ (j.val = n') := fun e => Nat.lt_irrefl _ (by rw [e] at hj; exact hj)
    have hj1 : j.val + 1 < n' + 1 := Nat.succ_lt_succ hj
    have h1 : sum (fun i : Fin (n'+1) => fpw lam i.val * (if i.val = j.val + 1 then (1 : F) else 0))
        = lam * fpw lam j.val := by
      refine (sum_single ⟨j.val + 1, hj1⟩ _ (fun i hi => ?_)).trans ?_
      · have hv : ¬ (i.val = j.val + 1) := fun e => hi (Fin.ext e)
        rw [ite_eq_right hv, rmul_zero]
      · show fpw lam (j.val + 1) * (if j.val + 1 = j.val + 1 then (1 : F) else 0) = lam * fpw lam j.val
        rw [ite_eq_left rfl, rmul_one]
        rfl
    have h2 : ∑ i, fpw lam i.val * (if j.val + 1 = n' + 1 then f i else 0) = 0 :=
      sum_eq_zero (fun i => by rw [ite_eq_right hne, rmul_zero])
    rw [h1, h2, ite_eq_right hne']
  | inr hj =>
    have hjn : j.val = n' := Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) hj
    have h1 : sum (fun i : Fin (n'+1) => fpw lam i.val * (if i.val = j.val + 1 then (1 : F) else 0)) = 0 := by
      refine sum_eq_zero (fun i => ?_)
      have hv : ¬ (i.val = j.val + 1) := fun e => by
        have := i.isLt
        rw [e, hjn] at this
        exact Nat.lt_irrefl _ this
      rw [ite_eq_right hv, rmul_zero]
    have h2 : ∑ i, fpw lam i.val * (if j.val + 1 = n' + 1 then f i else 0) = ∑ i, f i * fpw lam i.val :=
      sum_congr (fun i => by rw [ite_eq_left (by rw [hjn]), CRing.mul_comm])
    rw [h1, h2, ite_eq_left hjn, hjn]
    show (0 : F) - ∑ i, f i * fpw lam i.val
      = lam * fpw lam n' - (lam * fpw lam n' + ∑ i, f i * fpw lam i.val)
    ring

theorem comp_left {n' : Nat} (f : Fin (n'+1) → F) (lam : F) (w : Fin (n'+1) → F) :
    ∑ i, fpw lam i.val * mv (comp f) w i
      = lam * ∑ j, fpw lam j.val * w j - peval f lam * w ⟨n', Nat.lt_succ_self n'⟩ := by
  have e1 : ∑ i, fpw lam i.val * mv (comp f) w i = ∑ j, (∑ i, fpw lam i.val * comp f i j) * w j := by
    show ∑ i, fpw lam i.val * ∑ j, comp f i j * w j = _
    have e2 : ∀ i : Fin (n'+1), fpw lam i.val * ∑ j, comp f i j * w j
        = ∑ j, fpw lam i.val * comp f i j * w j := by
      intro i
      rw [← sum_mul_left]
      exact sum_congr (fun j => (CRing.mul_assoc _ _ _).symm)
    rw [sum_congr e2, sum_comm]
    exact sum_congr (fun j => sum_mul_right _ _)
  rw [e1, sum_congr (fun j => by rw [comp_col f lam j])]
  have e3 : ∀ j : Fin (n'+1), (lam * fpw lam j.val - (if j.val = n' then peval f lam else 0)) * w j
      = lam * (fpw lam j.val * w j) - (if j = ⟨n', Nat.lt_succ_self n'⟩ then peval f lam * w j else 0) := by
    intro j
    by_cases e : j = ⟨n', Nat.lt_succ_self n'⟩
    · rw [ite_eq_left e, ite_eq_left (congrArg Fin.val e)]
      ring
    · have hv : ¬ (j.val = n') := fun h => e (Fin.ext h)
      rw [ite_eq_right e, ite_eq_right hv]
      ring
  rw [sum_congr e3, sum_sub, sum_ite_eq, sum_mul_left]

theorem cnt_zero_false {r : Nat} {J : Fin r → Bool} (h : cnt J = 0) (t : Fin r) : J t = false := by
  cases e : J t with
  | false => rfl
  | true =>
    have h1 := cnt_ge_of_inj J (fun _ : Fin 1 => t) (fun a b _ => by
      cases fin_cases0 a with
      | inl ea =>
        cases fin_cases0 b with
        | inl eb => rw [ea, eb]
        | inr eb => obtain ⟨b', _⟩ := eb; exact b'.elim0
      | inr ea => obtain ⟨a', _⟩ := ea; exact a'.elim0) (fun _ => e)
    rw [h] at h1
    exact absurd h1 (Nat.not_succ_le_zero 0)

theorem cyclic_block {n' : Nat} (f : Fin (n'+1) → F)
    (hR : BilinRankLE (bil (pencil (comp f))) (n'+1)) :
    ∃ e : Fin (n'+1) → F, (∀ s t, e s = e t → s = t) ∧ ∀ t, peval f (e t) = 0 := by
  obtain ⟨e, z, J, hJ, hk⟩ := pencil_struct (comp f) hR
  have hc0 : cnt J = 0 := Nat.le_antisymm (by lin [cnt J, n'] using hJ) (Nat.zero_le _)
  have hz : ∀ (K : Nat) (c : Nat → F), (∀ t, ∃ i, i < K ∧ c i = e t) →
      ∀ x i, nwt (comp f) c K x i = 0 :=
    fun K c hc x i => kry_off (cnt_zero_false hc0) (hk K c hc x) i
  refine ⟨e, fun s s' hss => ?_, fun t => ?_⟩
  ·
    by_cases hs : s = s'
    · exact hs
    · exfalso
      let c : Nat → F := fun i => if h : i < n' then e (skip s ⟨i, h⟩) else 0
      have hcov : ∀ t, ∃ i, i < n' ∧ c i = e t := by
        intro t
        by_cases ht : t = s
        · obtain ⟨j, hj⟩ := skip_surj s s' (fun h => hs h.symm)
          refine ⟨j.val, j.isLt, ?_⟩
          show (if h : j.val < n' then e (skip s ⟨j.val, h⟩) else 0) = e t
          rw [dite_eq_left j.isLt, ht]
          show e (skip s j) = e s
          rw [hj, hss]
        · obtain ⟨j, hj⟩ := skip_surj s t ht
          refine ⟨j.val, j.isLt, ?_⟩
          show (if h : j.val < n' then e (skip s ⟨j.val, h⟩) else 0) = e t
          rw [dite_eq_left j.isLt]
          show e (skip s j) = e t
          rw [hj]
      have h1 := (comp_mon f c n' (Nat.lt_succ_self n')).2
      rw [hz n' c hcov (ev fz) ⟨n', Nat.lt_succ_self n'⟩] at h1
      exact Fld.one_ne_zero h1.symm
  ·
    let c : Nat → F := fun i => if h : i < n' then e (skip t ⟨i, h⟩) else e t
    have hcov : ∀ t', ∃ i, i < n' + 1 ∧ c i = e t' := by
      intro t'
      by_cases ht : t' = t
      · refine ⟨n', Nat.lt_succ_self n', ?_⟩
        show (if h : n' < n' then e (skip t ⟨n', h⟩) else e t) = e t'
        rw [dite_eq_right (fun h => Nat.lt_irrefl _ h), ht]
      · obtain ⟨j, hj⟩ := skip_surj t t' ht
        refine ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self n'), ?_⟩
        show (if h : j.val < n' then e (skip t ⟨j.val, h⟩) else e t) = e t'
        rw [dite_eq_left j.isLt]
        show e (skip t j) = e t'
        rw [hj]
    have hcn : c n' = e t := dite_eq_right (fun h => Nat.lt_irrefl _ h)
    have h0 : ∀ i, mv (comp f) (nwt (comp f) c n' (ev fz)) i - e t * nwt (comp f) c n' (ev fz) i = 0 := by
      intro i
      have := hz (n'+1) c hcov (ev fz) i
      rw [← hcn]
      exact this
    have hsum : ∑ i, fpw (e t) i.val
        * (mv (comp f) (nwt (comp f) c n' (ev fz)) i - e t * nwt (comp f) c n' (ev fz) i) = 0 :=
      sum_eq_zero (fun i => by rw [h0 i, rmul_zero])
    have e1 : ∀ i : Fin (n'+1), fpw (e t) i.val
        * (mv (comp f) (nwt (comp f) c n' (ev fz)) i - e t * nwt (comp f) c n' (ev fz) i)
        = fpw (e t) i.val * mv (comp f) (nwt (comp f) c n' (ev fz)) i
          - e t * (fpw (e t) i.val * nwt (comp f) c n' (ev fz) i) := fun i => by ring
    rw [sum_congr e1, sum_sub, comp_left f (e t), ← sum_mul_left,
      (comp_mon f c n' (Nat.lt_succ_self n')).2] at hsum
    have e2 : peval f (e t) = 0 := by
      have e3 : -(peval f (e t)) = 0 := by rw [← hsum]; ring
      rw [← rneg_neg (peval f (e t)), e3, rneg_zero]
    exact e2

theorem cyclic_block_lb {n' r : Nat} (f : Fin (n'+1) → F)
    (hno : ¬ ∃ e : Fin (n'+1) → F, (∀ s t, e s = e t → s = t) ∧ ∀ t, peval f (e t) = 0)
    (hR : BilinRankLE (bil (pencil (comp f))) r) : n' + 2 ≤ r := by
  obtain ⟨_, _, J, hJ, _⟩ := pencil_struct (comp f) hR
  cases Nat.lt_or_ge (n' + 1) r with
  | inl h => exact h
  | inr h =>
    have hr : r = n' + 1 := Nat.le_antisymm h (by lin [cnt J, n', r] using hJ)
    rw [hr] at hR
    exact absurd (cyclic_block f hR) hno

end

end LocalAlgebraRank.PencilKit
