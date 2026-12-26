import LocalAlgebraRank.Js2.J32

/-!
# `LocalAlgebraRank.Js2.Lemma3`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.Js2
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit LocalAlgebraRank.NilPeel LocalAlgebraRank.TightPlusOne

theorem l3_bor_l {x y : Bool} (h : x = true) : (x || y) = true := by rw [h]; rfl
theorem l3_bor_r {x y : Bool} (h : y = true) : (x || y) = true := by
  cases x with
  | false => exact h
  | true => rfl
theorem l3_bor_c {x y : Bool} (h : (x || y) = true) : x = true ∨ y = true := by
  cases x with
  | false => exact Or.inr h
  | true => exact Or.inl rfl
theorem l3_band_i {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by rw [hx, hy]; rfl
theorem l3_band_l {x y : Bool} (h : (x && y) = true) : x = true := by
  cases x with
  | false => exact Bool.noConfusion h
  | true => rfl
theorem l3_band_r {x y : Bool} (h : (x && y) = true) : y = true := by
  cases x with
  | false => exact Bool.noConfusion h
  | true => exact h
theorem l3_fin1 (i : Fin 1) : i = fz := by
  cases fin_cases0 i with
  | inl h => exact h
  | inr h => obtain ⟨j, _⟩ := h; exact j.elim0
theorem l3_fin_eq {n : Nat} {i j : Fin n} (h : Nat.beq i.val j.val = true) : i = j :=
  Fin.ext (Nat.eq_of_beq_eq_true h)
theorem l3_not_beq {n : Nat} {i j : Fin n} (h : i ≠ j) : (!Nat.beq i.val j.val) = true := by
  rw [nbeq_false (fun e => h (Fin.ext e))]; rfl
theorem l3_beq_ne {n : Nat} {i j : Fin n} (h : (!Nat.beq i.val j.val) = true) (e : i = j) : False := by
  rw [e, nbeq_self] at h; exact Bool.noConfusion h

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [FieldOps F] [Fld F]

def Plc {N : Nat} (T : Fin N → Fin N → Fin N → F) (e : Fin N → F) : Prop :=
  ∃ (U V Z1 Z2 : Fin N → Fin N → F) (k0 l0 : Fin N),
    (∀ q, U k0 q = e q) ∧ (∀ q, V l0 q = e q) ∧
    (∀ φ : Fin N → F, (∀ k, LocalAlgebraRank.Foundations.dot φ (U k) = 0) → ∀ i, φ i = 0) ∧
    (∀ φ : Fin N → F, (∀ l, LocalAlgebraRank.Foundations.dot φ (V l) = 0) → ∀ i, φ i = 0) ∧
    (∀ k l, ∃ c c' : F, ∀ q, bil T (U k) (V l) q = c * Z1 k q + c' * Z2 l q)

theorem expand_of_dual {N r : Nat} (φ : Fin r → Fin N → F) (σ : Fin N → Fin r) (a : Fin N → Fin N → F)
    (ha : ∀ k l, LocalAlgebraRank.Foundations.dot (φ (σ k)) (a l) = if k = l then 1 else 0)
    (hinj : ∀ z : Fin N → F, (∀ k, LocalAlgebraRank.Foundations.dot (φ (σ k)) z = 0) → ∀ j, z j = 0) :
    ∀ x q, x q = ∑ l, LocalAlgebraRank.Foundations.dot (φ (σ l)) x * a l q := by
  intro x q
  have h0 := hinj (fun j => x j - ∑ l, LocalAlgebraRank.Foundations.dot (φ (σ l)) x * a l j) (fun k => by
    rw [dot_sub_right, dot_lin]
    rw [sum_congr (fun l => by rw [ha k l]), sum_delta_r, rsub_self])
  exact req_of_sub_zero (h0 q)

theorem sel_id {N r : Nat} (u : Fin r → Fin N → F) (M : Fin r → Bool)
    (h0 : ∀ z : Fin N → F, (∀ t, M t = true → LocalAlgebraRank.Foundations.dot (u t) z = 0) → ∀ l, z l = 0) :
    ∃ (σ : Fin N → Fin r) (a : Fin N → Fin N → F),
      (∀ k l, σ k = σ l → k = l) ∧ (∀ k, M (σ k) = true) ∧
      (∀ k l, LocalAlgebraRank.Foundations.dot (u (σ k)) (a l) = if k = l then 1 else 0) ∧
      (∀ x q, x q = ∑ l, LocalAlgebraRank.Foundations.dot (u (σ l)) x * a l q) := by
  have hEi : ∀ z : Fin N → F, (∀ l, mv (idM N) z l = 0) → ∀ j, z j = 0 := fun z hz j => by
    rw [← mv_id z j]; exact hz j
  obtain ⟨σ, a, hσ, hM, hd, hker⟩ := sel_basis (idM N) hEi u M (fun z hz l => by
    rw [mv_id]
    exact h0 z (fun t ht => (dot_congr (fun _ => rfl) (fun i => (mv_id z i).symm)).trans (hz t ht)) l)
  have hinj : ∀ z : Fin N → F, (∀ k, LocalAlgebraRank.Foundations.dot (u (σ k)) z = 0) → ∀ j, z j = 0 := fun z hz =>
    hker z (fun k => (dot_congr (fun _ => rfl) (fun i => mv_id z i)).trans (hz k))
  exact ⟨σ, fun l => mv (idM N) (a l), hσ, hM, hd, expand_of_dual u σ _ hd hinj⟩

section alg
variable {N d : Nat} {T : Fin N → Fin N → Fin N → F} {e θ : Fin N → F} {E : Fin N → Fin d → F}

theorem mul4 (H : CAlg T e θ E) (x y z w : Fin N → F) (q : Fin N) :
    bil T (bil T x y) (bil T z w) q = bil T (bil T x z) (bil T y w) q := by
  rw [H.hA x y (bil T z w) q, bil_ext T (fun _ => rfl) (fun j => lcomm H y z w j) q, ← H.hA x z (bil T y w) q]

theorem place_of_split (H : CAlg T e θ E) {r : Nat} (hr : r ≤ N + N) {u v w : Fin r → Fin N → F}
    (hd : Decomp (bil T) u v w) (σI σJ : Fin N → Fin r) (a b : Fin N → Fin N → F)
    (hI : ∀ k l, σI k = σI l → k = l) (hJ : ∀ k l, σJ k = σJ l → k = l) (hIJ : ∀ k l, σI k ≠ σJ l)
    (ha : ∀ k l, LocalAlgebraRank.Foundations.dot (u (σI k)) (a l) = if k = l then 1 else 0)
    (hea : ∀ x q, x q = ∑ l, LocalAlgebraRank.Foundations.dot (u (σI l)) x * a l q)
    (hb : ∀ k l, LocalAlgebraRank.Foundations.dot (v (σJ k)) (b l) = if k = l then 1 else 0)
    (heb : ∀ x q, x q = ∑ l, LocalAlgebraRank.Foundations.dot (v (σJ l)) x * b l q) : Plc T e := by
  have hcov : ∀ t, img σI t = true ∨ img σJ t = true := fun t => by
    cases e1 : img σI t with
    | true => exact Or.inl rfl
    | false => exact Or.inr (cover2 σI σJ hI hJ hIJ hr t e1)

  have hprod : ∀ k l q, bil T (a k) (b l) q
      = LocalAlgebraRank.Foundations.dot (v (σI k)) (b l) * w (σI k) q + LocalAlgebraRank.Foundations.dot (u (σJ l)) (a k) * w (σJ l) q := by
    intro k l q
    rw [hd, sum_split2 σI σJ hI hJ hIJ hcov]
    have e1 : ∑ i, LocalAlgebraRank.Foundations.dot (u (σI i)) (a k) * LocalAlgebraRank.Foundations.dot (v (σI i)) (b l) * w (σI i) q
        = LocalAlgebraRank.Foundations.dot (v (σI k)) (b l) * w (σI k) q := by
      refine (sum_single k _ (fun i hi => by rw [ha i k, ite_eq_right hi, rzero_mul, rzero_mul])).trans ?_
      rw [ha k k, ite_eq_left rfl, CRing.one_mul]
    have e2 : ∑ j, LocalAlgebraRank.Foundations.dot (u (σJ j)) (a k) * LocalAlgebraRank.Foundations.dot (v (σJ j)) (b l) * w (σJ j) q
        = LocalAlgebraRank.Foundations.dot (u (σJ l)) (a k) * w (σJ l) q := by
      refine (sum_single l _ (fun j hj => by rw [hb j l, ite_eq_right hj, rmul_zero, rzero_mul])).trans ?_
      rw [hb l l, ite_eq_left rfl, rmul_one]
    rw [e1, e2]

  have hunit : ∀ (φ : Fin r → Fin N → F) (σ : Fin N → Fin r) (c : Fin N → Fin N → F),
      (∀ x q, x q = ∑ l, LocalAlgebraRank.Foundations.dot (φ (σ l)) x * c l q) → ∃ k0, LocalAlgebraRank.Foundations.dot θ (c k0) ≠ 0 := by
    intro φ σ c hc
    cases fin_or (fun k => fzero_em (LocalAlgebraRank.Foundations.dot θ (c k))) with
    | inr h => exact h
    | inl h =>
      exfalso
      have e1 : LocalAlgebraRank.Foundations.dot θ e = ∑ l, LocalAlgebraRank.Foundations.dot (φ (σ l)) e * LocalAlgebraRank.Foundations.dot θ (c l) := by
        rw [dot_congr (fun _ => rfl) (hc e), dot_lin]
      rw [sum_eq_zero (fun l => by rw [h l, rmul_zero]), H.hθe] at e1
      exact Fld.one_ne_zero e1
  obtain ⟨k0, hk0⟩ := hunit u σI a hea
  obtain ⟨l0, hl0⟩ := hunit v σJ b heb
  obtain ⟨a', ha'⟩ := H.hinv (a k0) hk0
  obtain ⟨b', hb'⟩ := H.hinv (b l0) hl0

  have hspan : ∀ (φ' : Fin r → Fin N → F) (σ : Fin N → Fin r) (c : Fin N → Fin N → F) (c' : Fin N → F) (j0 : Fin N),
      (∀ x q, x q = ∑ l, LocalAlgebraRank.Foundations.dot (φ' (σ l)) x * c l q) → (∀ q, bil T c' (c j0) q = e q) →
      ∀ φ : Fin N → F, (∀ k, LocalAlgebraRank.Foundations.dot φ (bil T c' (c k)) = 0) → ∀ i, φ i = 0 := by
    intro φ' σ c c' j0 hc hc' φ hφ i
    let y := bil T (c j0) (ev i)
    have hx : ∀ q, ev i q = ∑ l, LocalAlgebraRank.Foundations.dot (φ' (σ l)) y * bil T c' (c l) q := by
      intro q
      rw [← cancelL H hc' (ev i) q, bil_ext T (fun _ => rfl) (fun j => hc y j) q, bil_lin_right]
    have e1 : LocalAlgebraRank.Foundations.dot φ (ev i) = ∑ l, LocalAlgebraRank.Foundations.dot (φ' (σ l)) y * LocalAlgebraRank.Foundations.dot φ (bil T c' (c l)) := by
      rw [dot_congr (fun _ => rfl) hx, dot_lin]
    rw [dot_ev, sum_eq_zero (fun l => by rw [hφ l, rmul_zero])] at e1
    exact e1
  refine ⟨fun k => bil T a' (a k), fun l => bil T b' (b l), fun k => bil T (bil T a' b') (w (σI k)),
    fun l => bil T (bil T a' b') (w (σJ l)), k0, l0, ha', hb',
    hspan u σI a a' k0 hea ha', hspan v σJ b b' l0 heb hb', fun k l => ?_⟩
  refine ⟨LocalAlgebraRank.Foundations.dot (v (σI k)) (b l), LocalAlgebraRank.Foundations.dot (u (σJ l)) (a k), fun q => ?_⟩
  show bil T (bil T a' (a k)) (bil T b' (b l)) q = _
  rw [mul4 H, bil_ext T (fun _ => rfl) (fun j => hprod k l j) q, bil_add_right, bil_smul_right, bil_smul_right]

theorem lemma3 (H : CAlg T e θ E) {r : Nat} (hr : d + N = r) (hr2 : r + 1 ≤ N + N)
    (hmin : ¬ LocalAlgebraRank.Foundations.BilinRankLE (bil T) r) {u v w : Fin (r+1) → Fin N → F} (hd : Decomp (bil T) u v w) :
    Plc T e := by
  obtain ⟨σ1, α, p, σ2, β, hσ1, hd1, _, hexp1, hp0, hθp, hσ2, hM2, hd2, hexp2⟩ := core_sel H hd
  have hpne : LocalAlgebraRank.Foundations.dot θ p ≠ 0 := by rw [hθp]; exact Fld.one_ne_zero
  have h12 : ∀ i j, σ1 i ≠ σ2 j := fun i j h => by
    have h' := hM2 j
    rw [← h, img_of] at h'
    exact Bool.noConfusion h'
  obtain ⟨t0, ht0⟩ := exists_outside (fapp σ1 σ2) (show d + N < r + 1 by rw [hr]; exact Nat.lt_succ_self r)
  have h1t : ∀ i, σ1 i ≠ t0 := fun i h => ht0 (Fin.castAdd N i) (by rw [fapp_left]; exact h)
  have h2t : ∀ j, σ2 j ≠ t0 := fun j h => ht0 (Fin.natAdd d j) (by rw [fapp_right]; exact h)
  have hcov3 : ∀ t, (∃ i, σ1 i = t) ∨ (∃ j, σ2 j = t) ∨ t = t0 := by
    intro t
    cases e1 : img (fapp σ1 σ2) t with
    | true =>
      obtain ⟨i, hi⟩ := img_true e1
      cases fin_add_cases i with
      | inl h =>
        obtain ⟨i', hi'⟩ := h
        rw [hi', fapp_left] at hi
        exact Or.inl ⟨i', hi⟩
      | inr h =>
        obtain ⟨j', hj'⟩ := h
        rw [hj', fapp_right] at hi
        exact Or.inr (Or.inl ⟨j', hi⟩)
    | false =>
      have h := cover2 (fapp σ1 σ2) (fun _ : Fin 1 => t0) (fapp_inj σ1 σ2 hσ1 hσ2 h12)
        (fun i j _ => (l3_fin1 i).trans (l3_fin1 j).symm) (fun i _ h => ht0 i h)
        (show r + 1 ≤ d + N + 1 by rw [hr]; exact Nat.le_refl _) t e1
      obtain ⟨_, h'⟩ := img_true h
      exact Or.inr (Or.inr h'.symm)

  have hzp : ∀ z : Fin N → F, (∀ k, LocalAlgebraRank.Foundations.dot (u (σ1 k)) z = 0) → ∀ q, z q = LocalAlgebraRank.Foundations.dot θ z * p q := by
    intro z hz q
    have hy : LocalAlgebraRank.Foundations.dot θ (fun j => z j - LocalAlgebraRank.Foundations.dot θ z * p j) = 0 := by
      rw [dot_sub_right, dot_smul_right, hθp, rmul_one, rsub_self]
    have h0 : ∀ k, LocalAlgebraRank.Foundations.dot (u (σ1 k)) (fun j => z j - LocalAlgebraRank.Foundations.dot θ z * p j) = 0 := fun k => by
      rw [dot_sub_right, dot_smul_right, hz k, hp0 k, rmul_zero, rsub_self]
    have h := hexp1 (fun j => z j - LocalAlgebraRank.Foundations.dot θ z * p j) hy q
    rw [sum_eq_zero (fun k => by rw [h0 k, rzero_mul])] at h
    exact req_of_sub_zero h

  have hI0 : ∀ t, LocalAlgebraRank.Foundations.dot (u t) p ≠ 0 → ∀ z : Fin N → F,
      (∀ t', (img σ1 t' || Nat.beq t'.val t.val) = true → LocalAlgebraRank.Foundations.dot (u t') z = 0) → ∀ l, z l = 0 := by
    intro t ht z hz l
    have h1 : ∀ k, LocalAlgebraRank.Foundations.dot (u (σ1 k)) z = 0 := fun k => hz (σ1 k) (l3_bor_l (img_of σ1 k))
    have h2 : LocalAlgebraRank.Foundations.dot (u t) z = 0 := hz t (l3_bor_r (nbeq_self _))
    have hz' := hzp z h1
    have e1 : LocalAlgebraRank.Foundations.dot (u t) z = LocalAlgebraRank.Foundations.dot θ z * LocalAlgebraRank.Foundations.dot (u t) p := by
      rw [dot_congr (fun _ => rfl) hz', dot_smul_right]
    have hθz : LocalAlgebraRank.Foundations.dot θ z = 0 := (fmul_eq_zero (e1.symm.trans h2)).resolve_right ht
    rw [hz' l, hθz, rzero_mul]

  have hIdis : ∀ (t t' : Fin (r+1)) (σI : Fin N → Fin (r+1)), (∀ k, (img σ1 (σI k) || Nat.beq (σI k).val t.val) = true) →
      ∀ k, (∃ i, σ1 i = σI k) ∨ σI k = t := by
    intro t _ σI hM k
    cases l3_bor_c (hM k) with
    | inl h => exact Or.inl (img_true h)
    | inr h => exact Or.inr (l3_fin_eq h)
  cases fzero_em (LocalAlgebraRank.Foundations.dot (u t0) p) with
  | inr hne =>

    obtain ⟨σI, a, hσI, hMI, haI, heaI⟩ := sel_id u (fun t => img σ1 t || Nat.beq t.val t0.val) (hI0 t0 hne)
    have hIJ : ∀ k l, σI k ≠ σ2 l := fun k l h => by
      cases hIdis t0 t0 σI hMI k with
      | inl hi => obtain ⟨i, hi⟩ := hi; exact h12 i l (hi.trans h)
      | inr hi => exact h2t l (h.symm.trans hi)
    exact place_of_split H hr2 hd σI σ2 a β hσI hσ2 hIJ haI heaI hd2 hexp2
  | inl h0 =>

    have hu2 : ∀ l, LocalAlgebraRank.Foundations.dot (u (σ2 l)) p ≠ 0 := by
      intro l hl
      have hpb : ∀ q, bil T p (β l) q = 0 := by
        intro q
        rw [hd]
        refine sum_eq_zero (fun t => ?_)
        rcases hcov3 t with ⟨i, hi⟩ | ⟨j, hj⟩ | ht
        · rw [← hi, hp0 i, rzero_mul, rzero_mul]
        · rw [← hj]
          by_cases hjl : j = l
          · rw [hjl, hl, rzero_mul, rzero_mul]
          · rw [hd2 j l, ite_eq_right hjl, rmul_zero, rzero_mul]
        · rw [ht, h0, rzero_mul, rzero_mul]
      have hb0 := injL H hpne hpb
      have h1 := hd2 l l
      rw [ite_eq_left rfl, dot_zero_of hb0] at h1
      exact Fld.one_ne_zero h1.symm
    have hv0 : ∃ l0, LocalAlgebraRank.Foundations.dot (v t0) (β l0) ≠ 0 := by
      cases fin_or (fun l => fzero_em (LocalAlgebraRank.Foundations.dot (v t0) (β l))) with
      | inr h => exact h
      | inl hall =>
        exfalso
        apply hmin
        exact drop_term_right hd t0 (fun y => by
          rw [dot_congr (fun _ => rfl) (hexp2 y), dot_lin]
          exact sum_eq_zero (fun l => by rw [hall l, rmul_zero]))
    obtain ⟨l0, hl0⟩ := hv0
    obtain ⟨σI, a, hσI, hMI, haI, heaI⟩ :=
      sel_id u (fun t => img σ1 t || Nat.beq t.val (σ2 l0).val) (hI0 (σ2 l0) (hu2 l0))
    obtain ⟨σJ, b, hσJ, hMJ, hbJ, hebJ⟩ := sel_id v
      (fun t => (img σ2 t && !Nat.beq t.val (σ2 l0).val) || Nat.beq t.val t0.val) (fun z hz q => by
        have h1 : ∀ k, k ≠ l0 → LocalAlgebraRank.Foundations.dot (v (σ2 k)) z = 0 := fun k hk =>
          hz (σ2 k) (l3_bor_l (l3_band_i (img_of σ2 k) (l3_not_beq (fun e => hk (hσ2 k l0 e)))))
        have h2 : LocalAlgebraRank.Foundations.dot (v t0) z = 0 := hz t0 (l3_bor_r (nbeq_self _))
        have e1 : LocalAlgebraRank.Foundations.dot (v t0) z = ∑ l, LocalAlgebraRank.Foundations.dot (v (σ2 l)) z * LocalAlgebraRank.Foundations.dot (v t0) (β l) := by
          rw [dot_congr (fun _ => rfl) (hexp2 z), dot_lin]
        rw [sum_single l0 _ (fun l hl => by rw [h1 l hl, rzero_mul])] at e1
        have h3 : LocalAlgebraRank.Foundations.dot (v (σ2 l0)) z = 0 := (fmul_eq_zero (e1.symm.trans h2)).resolve_right hl0
        have h4 : ∀ k, LocalAlgebraRank.Foundations.dot (v (σ2 k)) z = 0 := fun k => by
          by_cases hk : k = l0
          · rw [hk]; exact h3
          · exact h1 k hk
        rw [hexp2 z q]
        exact sum_eq_zero (fun l => by rw [h4 l, rzero_mul]))
    have hIJ : ∀ k l, σI k ≠ σJ l := fun k l h => by
      cases l3_bor_c (hMJ l) with
      | inl hJl =>
        obtain ⟨j, hj⟩ := img_true (l3_band_l hJl)
        have hne := l3_band_r hJl
        cases hIdis (σ2 l0) (σ2 l0) σI hMI k with
        | inl hi => obtain ⟨i, hi⟩ := hi; exact h12 i j (hi.trans (h.trans hj.symm))
        | inr hi => exact l3_beq_ne hne (h.symm.trans hi)
      | inr hJl =>
        have ht := l3_fin_eq hJl
        cases hIdis (σ2 l0) (σ2 l0) σI hMI k with
        | inl hi => obtain ⟨i, hi⟩ := hi; exact h1t i (hi.trans (h.trans ht))
        | inr hi => exact h2t l0 (hi.symm.trans (h.trans ht))
    exact place_of_split H hr2 hd σI σJ a b hσI hσJ hIJ haI heaI hbJ hebJ

end alg

end

end LocalAlgebraRank.Js2
