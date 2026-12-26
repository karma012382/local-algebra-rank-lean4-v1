import LocalAlgebraRank.NilPeel.Alg

/-!
# `LocalAlgebraRank.NilPeel.Seesaw`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.NilPeel
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [CRing F]

def Lmat {n m p : Nat} (T : Fin n → Fin m → Fin p → F) (y : Fin m → F) : Fin p → Fin n → F :=
  fun k i => ∑ j, y j * T i j k

def Rmat {n m p : Nat} (T : Fin n → Fin m → Fin p → F) (x : Fin n → F) : Fin p → Fin m → F :=
  fun k j => ∑ i, x i * T i j k

theorem bil_Lmat {n m p : Nat} (T : Fin n → Fin m → Fin p → F) (x : Fin n → F) (y : Fin m → F)
    (k : Fin p) : bil T x y k = mv (Lmat T y) x k := by
  show ∑ i, ∑ j, x i * y j * T i j k = ∑ i, (∑ j, y j * T i j k) * x i
  refine sum_congr (fun i => ?_)
  rw [← sum_mul_right]
  exact sum_congr (fun j => by ring)

theorem bil_Rmat {n m p : Nat} (T : Fin n → Fin m → Fin p → F) (x : Fin n → F) (y : Fin m → F)
    (k : Fin p) : bil T x y k = mv (Rmat T x) y k := by
  show ∑ i, ∑ j, x i * y j * T i j k = ∑ j, (∑ i, x i * T i j k) * y j
  rw [sum_comm]
  refine sum_congr (fun j => ?_)
  rw [← sum_mul_right]
  exact sum_congr (fun i => by ring)

theorem pbar_L {N q : Nat} (T : Fin N → Fin N → Fin N → F) (π : Fin q → Fin N → F) (p : Fin q → F)
    (x y : Fin N → F) : dot (mv π (bil T x y)) p = dot (mvT (mm π (Lmat T y)) p) x := by
  rw [dot_comm, ← dot_mv]
  exact dot_congr (fun _ => rfl) (fun i =>
    (mv_congr π (fun k => bil_Lmat T x y k) i).trans (mv_mm π (Lmat T y) x i).symm)

theorem pbar_R {N q : Nat} (T : Fin N → Fin N → Fin N → F) (π : Fin q → Fin N → F) (p : Fin q → F)
    (x y : Fin N → F) : dot (mv π (bil T x y)) p = dot (mvT (mm π (Rmat T x)) p) y := by
  rw [dot_comm, ← dot_mv]
  exact dot_congr (fun _ => rfl) (fun i =>
    (mv_congr π (fun k => bil_Rmat T x y k) i).trans (mv_mm π (Rmat T x) y i).symm)

theorem pbar_of_basis {N q : Nat} (T : Fin N → Fin N → Fin N → F) (π : Fin q → Fin N → F)
    (p : Fin q → F) (x : Fin N → F) (h : ∀ j, dot (mv π (bil T x (ev j))) p = 0) :
    ∀ y, dot (mv π (bil T x y)) p = 0 := by
  intro y
  rw [pbar_R]
  apply dot_zero_of_left
  intro j
  have h1 := h j
  rw [pbar_R, dot_ev] at h1
  exact h1

theorem pbar_sub {N q : Nat} (π : Fin q → Fin N → F) (p : Fin q → F) (X Y : Fin N → F) :
    dot (mv π (fun k => X k - Y k)) p = dot (mv π X) p - dot (mv π Y) p := by
  rw [dot_congr (fun i => mv_sub π X Y i) (fun _ => rfl), dot_comm, dot_sub_right,
    dot_comm p (mv π X), dot_comm p (mv π Y)]

theorem pbar_decomp {N q r : Nat} {T : Fin N → Fin N → Fin N → F} {u v w : Fin r → Fin N → F}
    (hd : Decomp (bil T) u v w) (π : Fin q → Fin N → F) (p : Fin q → F) (x y : Fin N → F) :
    dot (mv π (bil T x y)) p = ∑ t, (dot (u t) x * dot (v t) y) * dot (mv π (w t)) p := by
  have e : ∀ i, mv π (bil T x y) i * p i = (∑ t, dot (u t) x * dot (v t) y * mv π (w t) i) * p i :=
    fun i => by rw [mv_decomp hd π x y i]
  exact (sum_congr e).trans (col_fun (fun t => dot (u t) x * dot (v t) y) (fun t => mv π (w t)) p)

theorem corr_dual' {N d : Nat} (E : Fin N → Fin d → F) (φ : Fin d → Fin N → F) (a : Fin d → Fin d → F)
    (ha : ∀ k l, dot (φ k) (mv E (a l)) = if k = l then 1 else 0) (x : Fin N → F) (k : Fin d) :
    dot (φ k) (mv E (fun j => ∑ k', dot (φ k') x * a k' j)) = dot (φ k) x := by
  rw [dot_mv, dot_lin]
  refine (sum_congr (fun l => ?_)).trans (sum_delta_r (fun l => dot (φ l) x) k)
  rw [← dot_mv, ha k l]

theorem mv_corr {N q d : Nat} (Q : Fin q → Fin N → F) (φ : Fin d → Fin N → F) (g : Fin d → Fin q → F)
    (x : Fin N → F) (i : Fin q) :
    mv (fun i l => Q i l - ∑ k, φ k l * g k i) x i = mv Q x i - ∑ k, dot (φ k) x * g k i := by
  show dot (fun l => Q i l - ∑ k, φ k l * g k i) x = dot (Q i) x - ∑ k, dot (φ k) x * g k i
  rw [dot_comm (fun l => Q i l - ∑ k, φ k l * g k i) x, dot_sub_right, dot_comm x (Q i)]
  have h2 : dot x (fun l => ∑ k, φ k l * g k i) = ∑ k, dot (φ k) x * g k i := by
    rw [dot_congr (fun _ => rfl) (fun l => sum_congr (fun k => CRing.mul_comm (φ k l) (g k i))),
      dot_lin]
    exact sum_congr (fun k => by rw [dot_comm x (φ k), CRing.mul_comm])
  rw [h2]

def projD {N d : Nat} (φ : Fin d → Fin N → F) (a : Fin d → Fin N → F) : Fin N → Fin N → F :=
  fun l l' => ev l l' - ∑ k, φ k l' * a k l

theorem projD_mv {N d : Nat} (φ : Fin d → Fin N → F) (a : Fin d → Fin N → F) (x : Fin N → F)
    (l : Fin N) : mv (projD φ a) x l = x l - ∑ k, dot (φ k) x * a k l :=
  (mv_corr ev φ a x l).trans (by rw [show mv ev x l = x l from dot_ev_left x l])

theorem projD_ker {N d : Nat} (φ : Fin d → Fin N → F) (a : Fin d → Fin N → F) (θ : Fin N → F)
    (hθ : ∀ l, dot θ (a l) = 0) (x : Fin N → F) : dot θ (mv (projD φ a) x) = dot θ x := by
  rw [dot_congr (fun _ => rfl) (projD_mv φ a x), dot_sub_right, dot_lin]
  rw [sum_eq_zero (fun k => by rw [hθ k, rmul_zero]), CRing.sub_eq, rneg_zero, radd_zero]

theorem projD_dual {N d : Nat} (φ : Fin d → Fin N → F) (a : Fin d → Fin N → F)
    (ha : ∀ k l, dot (φ k) (a l) = if k = l then 1 else 0) (x : Fin N → F) (k : Fin d) :
    dot (φ k) (mv (projD φ a) x) = 0 := by
  rw [dot_congr (fun _ => rfl) (projD_mv φ a x), dot_sub_right, dot_lin]
  have h1 : ∑ k', dot (φ k') x * dot (φ k) (a k') = dot (φ k) x := by
    refine (sum_congr (fun l => ?_)).trans (sum_delta_r (fun l => dot (φ l) x) k)
    rw [ha k l]
  rw [h1, rsub_self]

theorem radd_sub_cancel' (a b : F) : a + (b - a) = b := by ring

theorem mask3_false {a b c : Bool} (h : a = true ∨ b = true ∨ c = true) : (!a && !b && !c) = false := by
  cases a with
  | true => rfl
  | false =>
    cases b with
    | true => rfl
    | false =>
      cases c with
      | true => rfl
      | false =>
        exfalso
        cases h with
        | inl h1 => exact Bool.noConfusion h1
        | inr h2 =>
          cases h2 with
          | inl h3 => exact Bool.noConfusion h3
          | inr h4 => exact Bool.noConfusion h4

theorem mask3_true {a b c : Bool} (ha : a = false) (hb : b = false) (hc : c = false) :
    (!a && !b && !c) = true := by
  subst ha; subst hb; subst hc; rfl

end

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [FieldOps F] [Fld F]

theorem supp_zero' {r q c : Nat} (ω : Fin r → Fin q → F) (τ : Fin c → Fin r) (b : Fin c → Fin q → F)
    (hb : ∀ k l, dot (ω (τ k)) (b l) = if k = l then 1 else 0)
    (γ : Fin r → F) (hγ : ∀ t, img τ t = false → γ t = 0)
    (h0 : ∀ i, ∑ t, γ t * ω t i = 0) : ∀ t, γ t = 0 := by
  intro t
  cases e : img τ t with
  | false => exact hγ t e
  | true =>
    obtain ⟨l, hl⟩ := img_true e
    have h1 : ∑ i, (∑ t, γ t * ω t i) * b l i = 0 :=
      sum_eq_zero (fun i => by rw [h0 i, rzero_mul])
    rw [col_fun γ ω (b l)] at h1
    have h2 : ∑ t, γ t * dot (ω t) (b l) = γ (τ l) := by
      refine (sum_single (τ l) _ (fun t' ht' => ?_)).trans ?_
      · cases e' : img τ t' with
        | false => rw [hγ t' e', rzero_mul]
        | true =>
          obtain ⟨k', hk'⟩ := img_true e'
          have hne : k' ≠ l := fun ek => ht' (by rw [← hk', ek])
          rw [← hk', hb k' l, ite_eq_right hne, rmul_zero]
      · show γ (τ l) * dot (ω (τ l)) (b l) = γ (τ l)
        rw [hb l l, ite_eq_left rfl, rmul_one]
    rw [← hl]
    exact h2.symm.trans h1

theorem img_avoid {k₁ k2 r : Nat} (σI : Fin k₁ → Fin r) (σJ : Fin k2 → Fin r)
    (h : ∀ k, img σI (σJ k) = false) (k : Fin k₁) : img σJ (σI k) = false := by
  cases e : img σJ (σI k) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨k', hk'⟩ := img_true e
    have h1 := h k'
    rw [hk', img_of σI k] at h1
    exact Bool.noConfusion h1

theorem seesaw_rel {d m c r : Nat} {T : Fin (d+m) → Fin (d+m) → Fin (d+m) → F}
    {T' : Fin m → Fin m → Fin m → F} {e : Fin (d+m) → F} (hA : Assoc T) (he : UnitE T e)
    (P : Fin m → Fin (d+m) → F) (hP : MulHom T T' P) (hS : Onto P)
    (πM : Fin (c+1) → Fin (d+m) → F) (hπM : Onto πM)
    (hMl : ∀ x y, (∀ i, mv πM y i = 0) → ∀ i, mv πM (bil T x y) i = 0)
    (hMP : ∀ z : Fin m → F, ∃ x, (∀ i, mv πM x i = 0) ∧ ∀ i, mv P x i = z i)
    (hreq1 : ∀ p : Fin (c+1) → F, (∃ i, p i ≠ 0) → ∀ x, (∀ y, dot (mv πM (bil T x y)) p = 0) →
      (∀ y, (∀ i, mv πM y i = 0) → ∀ k, bil T x y k = 0) → ∀ k, x k = 0)
    (hreq2 : ∀ p : Fin (c+1) → F, (∃ i, p i ≠ 0) → ∀ a, (∀ i, mv πM a i = 0) →
      (∀ i, mv P a i = 0) → (∀ x y, dot (mv πM (bil T (bil T x a) y)) p = 0) → ∀ k, a k = 0)
    (hr : BilinRankLE (bil T) r) : ∃ s, BilinRankLE (bil T') s ∧ s + 2 * d ≤ r + 1 := by
  obtain ⟨u, v, w, hd⟩ := hr

  have hspan : ∀ q : Fin (c+1) → F, (∀ t, dot (mv πM (w t)) q = 0) → ∀ i, q i = 0 := by
    intro q hq i
    obtain ⟨x, hx⟩ := hπM (ev i)
    have h1 : dot (mv πM (bil T e x)) q = 0 := by
      rw [pbar_decomp hd πM q e x]
      exact sum_eq_zero (fun t => by rw [hq t, rmul_zero])
    have h2 : dot (mv πM (bil T e x)) q = q i :=
      (dot_congr (fun j => (mv_congr πM (he.1 x) j).trans (hx j)) (fun _ => rfl)).trans
        (dot_ev_left q i)
    exact h2.symm.trans h1
  obtain ⟨C0, b0, p, hC0inj, hbC, hpC, hpne⟩ : ∃ (C0 : Fin c → Fin r) (b0 : Fin c → Fin (c+1) → F)
      (p : Fin (c+1) → F), (∀ k l, C0 k = C0 l → k = l) ∧
      (∀ k l, dot (mv πM (w (C0 k))) (b0 l) = if k = l then 1 else 0) ∧
      (∀ k, dot (mv πM (w (C0 k))) p = 0) ∧ (∃ i, p i ≠ 0) := by
    obtain ⟨σ0, a0, hσ0, ha0⟩ := info_set (fun t => mv πM (w t)) hspan
    refine ⟨fun k => σ0 (Fin.succ k), fun l => a0 (Fin.succ l), a0 fz,
      fun k l e' => fin_succ_inj (hσ0 _ _ e'), fun k l => ?_, fun k => ?_, ?_⟩
    · have h : dot (mv πM (w (σ0 (Fin.succ k)))) (a0 (Fin.succ l))
          = if Fin.succ k = Fin.succ l then 1 else 0 := ha0 (Fin.succ k) (Fin.succ l)
      by_cases e' : k = l
      · rw [ite_eq_left e']; rw [ite_eq_left (congrArg Fin.succ e')] at h; exact h
      · rw [ite_eq_right e']; rw [ite_eq_right (succ_ne_succ e')] at h; exact h
    · have h : dot (mv πM (w (σ0 (Fin.succ k)))) (a0 fz) = if Fin.succ k = fz then 1 else 0 :=
        ha0 (Fin.succ k) fz
      rw [ite_eq_right (succ_ne_fz k)] at h; exact h
    · have hp1 : dot (mv πM (w (σ0 fz))) (a0 fz) = if (fz : Fin (c+1)) = fz then 1 else 0 :=
        ha0 fz fz
      rw [ite_eq_left rfl] at hp1
      cases fin_em (fun i => a0 fz i = 0) with
      | inr h => exact h
      | inl h =>
        exfalso
        rw [dot_zero_of h] at hp1
        exact Fld.one_ne_zero hp1.symm

  have factA : ∀ x y, (∀ t, img C0 t = false → dot (u t) x * dot (v t) y = 0) →
      dot (mv πM (bil T x y)) p = 0 := by
    intro x y hxy
    rw [pbar_decomp hd πM p x y]
    refine sum_eq_zero (fun t => ?_)
    cases e' : img C0 t with
    | false => rw [hxy t e', rzero_mul]
    | true =>
      obtain ⟨k, hk⟩ := img_true e'
      rw [← hk, hpC k, rmul_zero]

  have factB : ∀ x y, (∀ t, img C0 t = false → dot (u t) x * dot (v t) y = 0) →
      (∀ i, mv πM (bil T x y) i = 0) → ∀ k, bil T x y k = 0 := by
    intro x y hxy h0 k
    have hz : ∀ t, dot (u t) x * dot (v t) y = 0 :=
      supp_zero' (fun t => mv πM (w t)) C0 b0 hbC (fun t => dot (u t) x * dot (v t) y) hxy
        (fun i => (mv_decomp hd πM x y i).symm.trans (h0 i))
    rw [hd x y k]
    exact sum_eq_zero (fun t => by rw [hz t, rzero_mul])

  have claim1 : ∀ x, (∀ t, img C0 t = false → dot (u t) x = 0) → ∀ k, x k = 0 := by
    intro x hx
    apply hreq1 p hpne x
    · intro y
      exact factA x y (fun t ht => by rw [hx t ht, rzero_mul])
    · intro y hy
      exact factB x y (fun t ht => by rw [hx t ht, rzero_mul]) (hMl x y hy)

  obtain ⟨dR, ER, hER1, hER2, hER3⟩ :=
    ker_gen (fun j : Fin (d+m) => mvT (mm πM (Lmat T (ev j))) p)
  have hRp : ∀ z y, dot (mv πM (bil T (mv ER z) y)) p = 0 := by
    intro z
    apply pbar_of_basis
    intro j
    rw [pbar_L]
    exact hER1 z j
  obtain ⟨σI, aI, _, hI1, hIdual, hIinj⟩ := sel_basis ER hER2 u (fun t => !img C0 t)
    (fun z hz => claim1 (mv ER z) (fun t ht => hz t (bnot_of_false ht)))

  obtain ⟨d2, E2, hE21, hE22, hE23⟩ := ker_gen (fapp πM P : Fin ((c+1) + m) → Fin (d+m) → F)
  have hE2M : ∀ z i, mv πM (mv E2 z) i = 0 := by
    intro z i
    have h := hE21 z (Fin.castAdd m i)
    rw [fapp_left] at h
    exact h
  have hE2P : ∀ z i, mv P (mv E2 z) i = 0 := by
    intro z i
    have h := hE21 z (Fin.natAdd (c+1) i)
    rw [fapp_right] at h
    exact h
  have claim2 : ∀ z, (∀ t, (!img C0 t && !img σI t) = true → dot (v t) (mv E2 z) = 0) →
      ∀ l, mv E2 z l = 0 := by
    intro z hz
    apply hreq2 p hpne (mv E2 z) (hE2M z) (hE2P z)
    intro x y
    obtain ⟨cx, hcx1, hcx2⟩ : ∃ cx : Fin (d+m) → F, (∀ y', dot (mv πM (bil T cx y')) p = 0) ∧
        ∀ k, dot (u (σI k)) cx = dot (u (σI k)) x :=
      ⟨_, hRp _, corr_dual' ER (fun k => u (σI k)) aI hIdual x⟩
    have hx' : ∀ k, bil T (fun l => x l - cx l) (mv E2 z) k = 0 := by
      apply factB
      · intro t ht
        cases e' : img σI t with
        | true =>
          obtain ⟨k, hk⟩ := img_true e'
          rw [← hk, dot_sub_right, hcx2 k, rsub_self, rzero_mul]
        | false =>
          rw [hz t (band_mk (bnot_of_false ht) (bnot_of_false e')), rmul_zero]
      · exact hMl _ _ (hE2M z)
    have hxa : ∀ k, bil T x (mv E2 z) k = bil T cx (mv E2 z) k := fun k => by
      have h := hx' k
      rw [bil_sub_left] at h
      exact req_of_sub_zero h
    have e1 : dot (mv πM (bil T (bil T x (mv E2 z)) y)) p
        = dot (mv πM (bil T cx (bil T (mv E2 z) y))) p :=
      dot_congr (fun i => mv_congr πM (fun k =>
        (bil_ext T hxa (fun _ => rfl) k).trans (hA cx (mv E2 z) y k)) i) (fun _ => rfl)
    rw [e1]
    exact hcx1 _
  obtain ⟨σJ, aJ, hσJ, hJ1, hJdual, _⟩ := sel_basis E2 hE22 v (fun t => !img C0 t && !img σI t)
    claim2
  have hJC : ∀ k, img C0 (σJ k) = false := fun k => bnot_true (band_split (hJ1 k)).1
  have hJI : ∀ k, img σI (σJ k) = false := fun k => bnot_true (band_split (hJ1 k)).2

  have claim3 : ∀ b, (∀ t, (!img C0 t && !img σJ t) = true → dot (u t) b = 0) → ∀ k, b k = 0 := by
    intro b hb
    have hpb : ∀ y, dot (mv πM (bil T b y)) p = 0 := by
      intro y
      obtain ⟨cy, hcy1, hcy2⟩ : ∃ cy : Fin (d+m) → F, (∀ i, mv πM cy i = 0) ∧
          ∀ k, dot (v (σJ k)) cy = dot (v (σJ k)) y :=
        ⟨_, hE2M _, corr_dual' E2 (fun k => v (σJ k)) aJ hJdual y⟩
      have h1 : dot (mv πM (bil T b (fun l => y l - cy l))) p = 0 := by
        apply factA
        intro t ht
        cases e' : img σJ t with
        | true =>
          obtain ⟨k, hk⟩ := img_true e'
          rw [← hk, dot_sub_right, hcy2 k, rsub_self, rmul_zero]
        | false =>
          rw [hb t (band_mk (bnot_of_false ht) (bnot_of_false e')), rzero_mul]
      have h2 : dot (mv πM (bil T b cy)) p = 0 := dot_zero_of_left (fun i => hMl b cy hcy1 i)
      rw [dot_congr (fun i => mv_congr πM (fun k => bil_sub_right T b y cy k) i) (fun _ => rfl),
        pbar_sub, h2, CRing.sub_eq, rneg_zero, radd_zero] at h1
      exact h1
    obtain ⟨z, hz⟩ := hER3 b (fun j => by rw [← pbar_L]; exact hpb (ev j))
    have hz0 : ∀ j, z j = 0 := hIinj z (fun k =>
      (dot_congr (fun _ => rfl) hz).symm.trans
        (hb _ (band_mk (hI1 k) (bnot_of_false (img_avoid σI σJ hJI k)))))
    intro l
    rw [hz l]
    exact dot_zero_of hz0

  obtain ⟨σE, aE, hσE, hE1, hEP, hEdual, _⟩ := rel_info (c := m) (d := d) P hS u
    (fun t => !img C0 t && !img σJ t) (fun x _ hx => claim3 x hx)
  have hEC : ∀ k, img C0 (σE k) = false := fun k => bnot_true (band_split (hE1 k)).1
  have hEJ : ∀ k, img σJ (σE k) = false := fun k => bnot_true (band_split (hE1 k)).2

  have hdim : d + m ≤ d2 + ((c+1) + m) := by
    refine dim_count (fapp πM P : Fin ((c+1) + m) → Fin (d+m) → F) (fun wv => ?_) E2 hE23
    obtain ⟨x1, hx1⟩ := hπM (fun i => wv (Fin.castAdd m i))
    obtain ⟨y1, hy1M, hy1P⟩ := hMP (fun j => wv (Fin.natAdd (c+1) j) - mv P x1 j)
    refine ⟨fun l => x1 l + y1 l, fun i => ?_⟩
    cases fin_add_cases i with
    | inl hi =>
      obtain ⟨i', rfl⟩ := hi
      rw [fapp_left]
      show mv πM (fun l => x1 l + y1 l) i' = _
      rw [mv_add, hx1 i', hy1M i', radd_zero]
    | inr hi =>
      obtain ⟨j, rfl⟩ := hi
      rw [fapp_right]
      show mv P (fun l => x1 l + y1 l) j = _
      rw [mv_add, hy1P j]
      exact radd_sub_cancel' _ _

  obtain ⟨SP, hSP⟩ := sect_of_surj P hS
  obtain ⟨SM, hSM⟩ : ∃ SM : Fin (d+m) → Fin m → F,
      ∀ z, (∀ i, mv πM (mv SM z) i = 0) ∧ ∀ i, mv P (mv SM z) i = z i := by
    have h1 : ∀ j : Fin m, ∃ x : Fin (d+m) → F, (∀ i, mv πM x i = 0) ∧ ∀ i, mv P x i = ev j i :=
      fun j => hMP (ev j)
    obtain ⟨X, hX⟩ := fin_choice h1
    have e1 : ∀ z l, mv (fun l j => X j l) z l = ∑ j, z j * X j l := fun z l =>
      sum_congr (fun j => CRing.mul_comm _ _)
    refine ⟨fun l j => X j l, fun z => ⟨fun i => ?_, fun i => ?_⟩⟩
    · rw [mv_congr πM (e1 z) i, mv_lin]
      exact sum_eq_zero (fun j => by rw [(hX j).1 i, rmul_zero])
    · rw [mv_congr P (e1 z) i, mv_lin]
      refine (sum_congr (fun j => ?_)).trans (sum_delta_r z i)
      exact congrArg (fun q => z j * q) ((hX j).2 i)

  obtain ⟨EL, hEL1, hEL2⟩ : ∃ EL : Fin (d+m) → Fin m → F,
      (∀ z i, mv P (mv EL z) i = z i) ∧ (∀ z k, dot (u (σE k)) (mv EL z) = 0) := by
    refine ⟨mm (projD (fun k => u (σE k)) aE) SP, fun z i => ?_, fun z k => ?_⟩
    · show dot (P i) (mv (mm (projD (fun k => u (σE k)) aE) SP) z) = z i
      rw [dot_congr (fun _ => rfl) (mv_mm (projD (fun k => u (σE k)) aE) SP z),
        projD_ker (fun k => u (σE k)) aE (P i) (fun l => hEP l i)]
      exact hSP z i
    · rw [dot_congr (fun _ => rfl) (mv_mm (projD (fun k => u (σE k)) aE) SP z)]
      exact projD_dual (fun k => u (σE k)) aE hEdual (mv SP z) k

  obtain ⟨ER', hR1, hR2, hR3⟩ : ∃ ER' : Fin (d+m) → Fin m → F,
      (∀ z i, mv πM (mv ER' z) i = 0) ∧ (∀ z i, mv P (mv ER' z) i = z i) ∧
      (∀ z k, dot (v (σJ k)) (mv ER' z) = 0) := by
    refine ⟨mm (projD (fun k => v (σJ k)) (fun k => mv E2 (aJ k))) SM, fun z i => ?_,
      fun z i => ?_, fun z k => ?_⟩
    · show dot (πM i) (mv (mm (projD (fun k => v (σJ k)) (fun k => mv E2 (aJ k))) SM) z) = 0
      rw [dot_congr (fun _ => rfl) (mv_mm (projD (fun k => v (σJ k)) (fun k => mv E2 (aJ k))) SM z),
        projD_ker (fun k => v (σJ k)) (fun k => mv E2 (aJ k)) (πM i) (fun l => hE2M (aJ l) i)]
      exact (hSM z).1 i
    · show dot (P i) (mv (mm (projD (fun k => v (σJ k)) (fun k => mv E2 (aJ k))) SM) z) = z i
      rw [dot_congr (fun _ => rfl) (mv_mm (projD (fun k => v (σJ k)) (fun k => mv E2 (aJ k))) SM z),
        projD_ker (fun k => v (σJ k)) (fun k => mv E2 (aJ k)) (P i) (fun l => hE2P (aJ l) i)]
      exact (hSM z).2 i
    · rw [dot_congr (fun _ => rfl) (mv_mm (projD (fun k => v (σJ k)) (fun k => mv E2 (aJ k))) SM z)]
      exact projD_dual (fun k => v (σJ k)) (fun k => mv E2 (aJ k)) hJdual (mv SM z) k

  obtain ⟨Λ, hΛM, hΛC⟩ : ∃ Λ : Fin m → Fin (d+m) → F,
      (∀ x, (∀ i, mv πM x i = 0) → ∀ i, mv Λ x i = mv P x i) ∧ (∀ k i, mv Λ (w (C0 k)) i = 0) := by
    refine ⟨fun i l => P i l - ∑ k, mvT πM (b0 k) l * mv P (w (C0 k)) i, fun x hx i => ?_,
      fun k i => ?_⟩
    · rw [mv_corr P (fun k => mvT πM (b0 k)) (fun k i => mv P (w (C0 k)) i) x i]
      rw [sum_eq_zero (fun k => by rw [← dot_mv, dot_zero_of hx, rzero_mul]), CRing.sub_eq, rneg_zero,
        radd_zero]
    · rw [mv_corr P (fun k => mvT πM (b0 k)) (fun k i => mv P (w (C0 k)) i) (w (C0 k)) i]
      have h1 : ∑ k', dot (mvT πM (b0 k')) (w (C0 k)) * mv P (w (C0 k')) i = mv P (w (C0 k)) i := by
        refine (sum_congr (fun l => ?_)).trans (sum_delta_r (fun l => mv P (w (C0 l)) i) k)
        rw [← dot_mv, dot_comm, hbC k l, CRing.mul_comm]
      rw [h1, rsub_self]

  have hzero : ∀ t, (!img C0 t && !img σJ t && !img σE t) = false →
      ∀ (z z' : Fin m → F) k, dot (mvT EL (u t)) z * dot (mvT ER' (v t)) z' * mv Λ (w t) k = 0 := by
    intro t hSt z z' k
    cases e1 : img C0 t with
    | true =>
      obtain ⟨k0, hk0⟩ := img_true e1
      rw [← hk0, hΛC k0 k, rmul_zero]
    | false =>
      cases e2 : img σJ t with
      | true =>
        obtain ⟨k0, hk0⟩ := img_true e2
        rw [← hk0, ← dot_mv (v (σJ k0)) ER' z', hR3 z' k0, rmul_zero, rzero_mul]
      | false =>
        cases e3 : img σE t with
        | true =>
          obtain ⟨k0, hk0⟩ := img_true e3
          rw [← hk0, ← dot_mv (u (σE k0)) EL z, hEL2 z k0, rzero_mul, rzero_mul]
        | false =>
          exfalso
          rw [mask3_true e1 e2 e3] at hSt
          exact Bool.noConfusion hSt
  have hcomp := compress (fun t => mvT EL (u t)) (fun t => mvT ER' (v t)) (fun t => mv Λ (w t))
    (fun t => !img C0 t && !img σJ t && !img σE t) (decomp_xform hd EL ER' Λ) hzero
  have hfin : BilinRankLE (bil T') (cnt (fun t => !img C0 t && !img σJ t && !img σE t)) := by
    refine rank_congr (fun z z' k => ?_) hcomp
    show mv Λ (bil T (mv EL z) (mv ER' z')) k = bil T' z z' k
    rw [hΛM _ (hMl _ _ (hR1 z')) k, hP]
    exact bil_ext T' (fun j => hEL1 z j) (fun j => hR2 z' j) k
  have h3 := cnt_avoid3 (fun t => !img C0 t && !img σJ t && !img σE t) C0 σJ σE hC0inj hσJ hσE
    (fun i j => img_false (hJC j) i) (fun i j => img_false (hEC j) i)
    (fun i j => img_false (hEJ j) i)
    (fun i => mask3_false (Or.inl (img_of C0 i)))
    (fun i => mask3_false (Or.inr (Or.inl (img_of σJ i))))
    (fun i => mask3_false (Or.inr (Or.inr (img_of σE i))))
  refine ⟨cnt (fun t => !img C0 t && !img σJ t && !img σE t), hfin, ?_⟩
  rw [Nat.two_mul]
  lin [cnt (fun t => !img C0 t && !img σJ t && !img σE t), c, d2, d, m, r] using h3, hdim

end

end LocalAlgebraRank.NilPeel
