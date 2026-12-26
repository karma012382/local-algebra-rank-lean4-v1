import LocalAlgebraRank.PencilKit.Span

/-!
# `LocalAlgebraRank.PencilKit.Strassen`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.PencilKit
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [FieldOps F] [Fld F]

theorem mul_sub' (a b c : F) : a * (b - c) = a * b - a * c := by ring

theorem sum_mul_delta {n : Nat} (f : Fin n → F) (l : Fin n) :
    ∑ k, f k * (if k = l then 1 else 0) = f l := by
  refine (sum_congr (fun k => ?_)).trans (sum_ite_eq l f)
  by_cases e : k = l
  · rw [ite_eq_left e, ite_eq_left e, rmul_one]
  · rw [ite_eq_right e, ite_eq_right e, rmul_zero]

theorem not_false_img {b : Bool} (h : (!b) = false) : b = true := by
  cases b with
  | true => rfl
  | false => exact Bool.noConfusion (h : true = false)

def onI {k r : Nat} (σ : Fin k → Fin r) (c : Fin r → F) (s : Fin r) : F := if img σ s = true then c s else 0
def offI {k r : Nat} (σ : Fin k → Fin r) (c : Fin r → F) (s : Fin r) : F := if img σ s = true then 0 else c s

theorem on_off {k r : Nat} (σ : Fin k → Fin r) (c : Fin r → F) (s : Fin r) :
    c s = onI σ c s + offI σ c s := by
  show c s = (if img σ s = true then c s else 0) + (if img σ s = true then 0 else c s)
  cases img σ s with
  | true => rw [ite_eq_left rfl, ite_eq_left rfl, radd_zero]
  | false =>
    rw [ite_eq_right (fun h => Bool.noConfusion h), ite_eq_right (fun h => Bool.noConfusion h),
      CRing.zero_add]

theorem sum_onI_mul {k r : Nat} (σ : Fin k → Fin r) (hσ : ∀ a b, σ a = σ b → a = b) (c f : Fin r → F) :
    ∑ s, onI σ c s * f s = ∑ l, c (σ l) * f (σ l) := by
  refine Eq.trans (sum_congr (fun s => ?_)) (sum_img_of σ hσ (fun s => c s * f s))
  show (if img σ s = true then c s else 0) * f s = if img σ s = true then c s * f s else 0
  cases img σ s with
  | true => rw [ite_eq_left rfl, ite_eq_left rfl]
  | false => rw [ite_eq_right (fun h => Bool.noConfusion h), ite_eq_right (fun h => Bool.noConfusion h), rzero_mul]

def cmt {n : Nat} (X Y : Fin n → Fin n → F) : Fin n → Fin n → F := fun i j => mm X Y i j - mm Y X i j

def act {n r : Nat} (c : Fin r → F) (p v : Fin r → Fin n → F) (x : Fin n → F) : Fin n → F :=
  fun i => ∑ t, c t * dot (v t) x * p t i

def Lf {n r : Nat} (uh : Fin r → Fin n → F) (c : Fin r → F) : Fin n → F := fun i => ∑ t, c t * uh t i

def Rf {n r : Nat} (v : Fin r → Fin n → F) (x : Fin n → F) : Fin r → F := fun t => dot (v t) x

def Qf {n r : Nat} (uh v : Fin r → Fin n → F) (c : Fin r → F) : Fin r → F := fun t => c t - dot (v t) (Lf uh c)

def dg {r : Nat} (d c : Fin r → F) : Fin r → F := fun t => d t * c t

def phiV {n r : Nat} (uh : Fin r → Fin n → F) (σ : Fin n → Fin r) (a : Fin n → Fin n → F) (s : Fin r) :
    Fin r → F :=
  fun t => ev s t - ∑ l, dot (uh s) (a l) * ev (σ l) t

def uhat {n r : Nat} (α : Fin r → F) (p : Fin r → Fin n → F) : Fin r → Fin n → F := fun t i => α t * p t i

def hatc {r : Nat} (β α : Fin r → F) : Fin r → F := fun t => β t * FieldOps.inv (α t)
def resc {r : Nat} (β α : Fin r → F) : Fin r → F := fun t => β t - hatc β α t * α t

def gen1 {n r : Nat} (α β γ : Fin r → F) (p : Fin r → Fin n → F) (X Y : Fin n → Fin n → F)
    (σ : Fin n → Fin r) (a : Fin n → Fin n → F) (s : Fin r) : Fin n → F :=
  fun i => if α s = 0 then resc γ α s * mv X (p s) i - resc β α s * mv Y (p s) i
    else Lf (uhat α p) (dg (hatc β α) (phiV (uhat α p) σ a s)) i

def gen2 {n r : Nat} (α γ : Fin r → F) (p : Fin r → Fin n → F)
    (σ : Fin n → Fin r) (a : Fin n → Fin n → F) (s : Fin r) : Fin n → F :=
  fun i => if α s = 0 then p s i else Lf (uhat α p) (dg (hatc γ α) (phiV (uhat α p) σ a s)) i

theorem mv_msub {n : Nat} (M N : Fin n → Fin n → F) (c : Fin n → F) (i : Fin n) :
    mv (fun i j => M i j - N i j) c i = mv M c i - mv N c i := by
  show ∑ j, (M i j - N i j) * c j = ∑ j, M i j * c j - ∑ j, N i j * c j
  rw [← sum_sub]
  exact sum_congr (fun j => by ring)

theorem mv_cmt {n : Nat} (X Y : Fin n → Fin n → F) (c : Fin n → F) (i : Fin n) :
    mv (cmt X Y) c i = mv X (mv Y c) i - mv Y (mv X c) i := by
  show ∑ j, (mm X Y i j - mm Y X i j) * c j = _
  have e : ∀ j, (mm X Y i j - mm Y X i j) * c j = mm X Y i j * c j - mm Y X i j * c j :=
    fun j => by ring
  rw [sum_congr e, sum_sub, ← mv_mm X Y c i, ← mv_mm Y X c i]
  rfl

theorem act_eq_Lf {n r : Nat} (α : Fin r → F) (p v : Fin r → Fin n → F) (y : Fin n → F) (i : Fin n) :
    act α p v y i = Lf (uhat α p) (Rf v y) i :=
  sum_congr (fun t => by
    show α t * dot (v t) y * p t i = dot (v t) y * (α t * p t i)
    ring)

theorem act_split {n r : Nat} (α β : Fin r → F) (p v : Fin r → Fin n → F) (y : Fin n → F) (i : Fin n) :
    act β p v y i = Lf (uhat α p) (dg (hatc β α) (Rf v y)) i + act (resc β α) p v y i := by
  show ∑ t, β t * dot (v t) y * p t i
    = ∑ t, hatc β α t * dot (v t) y * (α t * p t i) + ∑ t, resc β α t * dot (v t) y * p t i
  rw [← sum_add]
  refine sum_congr (fun t => ?_)
  show β t * dot (v t) y * p t i
    = hatc β α t * dot (v t) y * (α t * p t i) + (β t - hatc β α t * α t) * dot (v t) y * p t i
  ring

theorem resc_zero {r : Nat} (β α : Fin r → F) {t : Fin r} (h : α t ≠ 0) : resc β α t = 0 := by
  show β t - β t * FieldOps.inv (α t) * α t = 0
  rw [CRing.mul_assoc, finv_mul h]
  ring

theorem Lf_dg_lc {n r m : Nat} (uh : Fin r → Fin n → F) (d c : Fin r → F) (e : Fin m → F)
    (b : Fin m → Fin r → F) (hc : ∀ t, c t = ∑ s, e s * b s t) (i : Fin n) :
    Lf uh (dg d c) i = ∑ s, e s * Lf uh (dg d (b s)) i := by
  show ∑ t, d t * c t * uh t i = ∑ s, e s * ∑ t, d t * b s t * uh t i
  have e1 : ∀ t, d t * c t * uh t i = ∑ s, e s * (d t * b s t * uh t i) := by
    intro t
    rw [hc t, ← sum_mul_left, ← sum_mul_right]
    exact sum_congr (fun s => by ring)
  rw [sum_congr e1, sum_comm]
  exact sum_congr (fun s => sum_mul_left _ _)

theorem LQ_zero {n r : Nat} {α : Fin r → F} {p v : Fin r → Fin n → F}
    (hI : ∀ x i, x i = act α p v x i) (c : Fin r → F) (i : Fin n) :
    Lf (uhat α p) (Qf (uhat α p) v c) i = 0 := by
  show ∑ t, (c t - dot (v t) (Lf (uhat α p) c)) * uhat α p t i = 0
  have e : ∀ t, (c t - dot (v t) (Lf (uhat α p) c)) * uhat α p t i
      = c t * uhat α p t i - Rf v (Lf (uhat α p) c) t * uhat α p t i := fun t => by
    show _ = c t * uhat α p t i - dot (v t) (Lf (uhat α p) c) * uhat α p t i
    ring
  rw [sum_congr e, sum_sub]
  have h2 : ∑ t, Rf v (Lf (uhat α p) c) t * uhat α p t i = Lf (uhat α p) c i :=
    (act_eq_Lf α p v (Lf (uhat α p) c) i).symm.trans (hI _ i).symm
  rw [h2]
  exact rsub_self _

theorem kerL {n r : Nat} (uh : Fin r → Fin n → F) (σ : Fin n → Fin r) (a : Fin n → Fin n → F)
    (hσ : ∀ k l, σ k = σ l → k = l) (hdual : ∀ k l, dot (uh (σ k)) (a l) = if k = l then 1 else 0)
    (c : Fin r → F) (hc : ∀ i, Lf uh c i = 0) (t : Fin r) :
    c t = ∑ s, offI σ c s * phiV uh σ a s t := by
  have hB : ∀ l, ∑ s, offI σ c s * dot (uh s) (a l) = -(c (σ l)) := by
    intro l
    have h0 : ∑ s, c s * dot (uh s) (a l) = 0 := by
      have e : dot (a l) (Lf uh c) = ∑ s, c s * dot (a l) (uh s) := dot_lin (a l) c uh
      rw [dot_zero_of hc] at e
      refine Eq.trans (sum_congr (fun s => ?_)) e.symm
      rw [dot_comm]
    have h1 : ∑ s, onI σ c s * dot (uh s) (a l) = c (σ l) := by
      rw [sum_onI_mul σ hσ c (fun s => dot (uh s) (a l))]
      exact (sum_congr (fun k => by rw [hdual k l])).trans (sum_mul_delta (fun k => c (σ k)) l)
    have h2 : ∀ s, offI σ c s * dot (uh s) (a l)
        = c s * dot (uh s) (a l) - onI σ c s * dot (uh s) (a l) := by
      intro s
      rw [on_off σ c s]
      ring
    rw [sum_congr h2, sum_sub, h0, h1]
    ring
  have e1 : ∀ s, offI σ c s * phiV uh σ a s t
      = offI σ c s * ev s t - ∑ l, offI σ c s * dot (uh s) (a l) * ev (σ l) t := by
    intro s
    show offI σ c s * (ev s t - ∑ l, dot (uh s) (a l) * ev (σ l) t) = _
    rw [mul_sub', ← sum_mul_left]
    exact congrArg (HSub.hSub (offI σ c s * ev s t))
      (sum_congr (fun l => (CRing.mul_assoc _ _ _).symm))
  have e2 : ∑ s, ∑ l, offI σ c s * dot (uh s) (a l) * ev (σ l) t = ∑ l, -(c (σ l)) * ev (σ l) t := by
    rw [sum_comm]
    refine sum_congr (fun l => ?_)
    rw [sum_mul_right, hB l]
  have e3 : ∑ l, c (σ l) * ev (σ l) t = onI σ c t :=
    (sum_onI_mul σ hσ c (fun s => ev s t)).symm.trans (ev_expand (onI σ c) t).symm
  have e4 : ∑ s, offI σ c s * ev s t = offI σ c t := (ev_expand (offI σ c) t).symm
  have e5 : ∑ l, -(c (σ l)) * ev (σ l) t = -(∑ l, c (σ l) * ev (σ l) t) := by
    rw [← sum_neg]; exact sum_congr (fun l => rneg_mul _ _)
  rw [sum_congr e1, sum_sub, e2, e4, e5, e3, on_off σ c t]
  ring

theorem Lf_phi_zero {n r : Nat} (α : Fin r → F) (p : Fin r → Fin n → F) (σ : Fin n → Fin r)
    (a : Fin n → Fin n → F) (d : Fin r → F) {s : Fin r} (hs : α s = 0) (i : Fin n) :
    Lf (uhat α p) (dg d (phiV (uhat α p) σ a s)) i = 0 := by
  have hu : ∀ j, uhat α p s j = 0 := fun j => by
    show α s * p s j = 0
    rw [hs, rzero_mul]
  have hphi : ∀ t, phiV (uhat α p) σ a s t = ev s t := by
    intro t
    show ev s t - ∑ l, dot (uhat α p s) (a l) * ev (σ l) t = ev s t
    have h0 : ∑ l, dot (uhat α p s) (a l) * ev (σ l) t = 0 :=
      sum_eq_zero (fun l => by rw [dot_zero_of_left hu, rzero_mul])
    rw [h0]
    ring
  refine sum_eq_zero (fun t => ?_)
  show d t * phiV (uhat α p) σ a s t * uhat α p t i = 0
  rw [hphi t]
  by_cases e : t = s
  · rw [e, hu i, rmul_zero]
  · show d t * (if t = s then 1 else 0) * uhat α p t i = 0
    rw [ite_eq_right e]
    ring

theorem comp_S {n r : Nat} (uh v : Fin r → Fin n → F) (b g : Fin r → F) (x : Fin n → F) (i : Fin n) :
    Lf uh (dg b (Rf v (Lf uh (dg g (Rf v x))))) i - Lf uh (dg g (Rf v (Lf uh (dg b (Rf v x))))) i
      = Lf uh (dg g (Qf uh v (dg b (Rf v x)))) i - Lf uh (dg b (Qf uh v (dg g (Rf v x)))) i := by
  show ∑ t, b t * dot (v t) (Lf uh (dg g (Rf v x))) * uh t i
      - ∑ t, g t * dot (v t) (Lf uh (dg b (Rf v x))) * uh t i
    = ∑ t, g t * (b t * dot (v t) x - dot (v t) (Lf uh (dg b (Rf v x)))) * uh t i
      - ∑ t, b t * (g t * dot (v t) x - dot (v t) (Lf uh (dg g (Rf v x)))) * uh t i
  rw [← sum_sub, ← sum_sub]
  exact sum_congr (fun t => by ring)

theorem peel1 {n r : Nat} (X Y : Fin n → Fin n → F) (p v : Fin r → Fin n → F) (d e : Fin r → F)
    (x : Fin n → F) (i : Fin n) :
    mv X (act e p v x) i - mv Y (act d p v x) i
      = ∑ t, dot (v t) x * (e t * mv X (p t) i - d t * mv Y (p t) i) := by
  have h1 : mv X (act e p v x) i = ∑ t, (e t * dot (v t) x) * mv X (p t) i :=
    mv_lin X (fun t => e t * dot (v t) x) p i
  have h2 : mv Y (act d p v x) i = ∑ t, (d t * dot (v t) x) * mv Y (p t) i :=
    mv_lin Y (fun t => d t * dot (v t) x) p i
  rw [h1, h2, ← sum_sub]
  exact sum_congr (fun t => by ring)

theorem peel2 {n r : Nat} (p v : Fin r → Fin n → F) (d e : Fin r → F) (y z : Fin n → F) (i : Fin n) :
    act d p v y i - act e p v z i = ∑ t, (d t * dot (v t) y - e t * dot (v t) z) * p t i := by
  show ∑ t, d t * dot (v t) y * p t i - ∑ t, e t * dot (v t) z * p t i = _
  rw [← sum_sub]
  exact sum_congr (fun t => by ring)

theorem norm_info {n r : Nat} {p v : Fin r → Fin n → F} {α : Fin r → F}
    (hI : ∀ x i, x i = act α p v x i) :
    ∃ (σ : Fin n → Fin r) (a : Fin n → Fin n → F), (∀ k l, σ k = σ l → k = l) ∧
      (∀ k l, dot (uhat α p (σ k)) (a l) = if k = l then 1 else 0) ∧
      (∀ s, α s = 0 → img σ s = false) ∧ (∀ s, (!img σ s) = false → α s ≠ 0) := by
  have hker : ∀ z : Fin n → F, (∀ t, dot (uhat α p t) z = 0) → ∀ i, z i = 0 := by
    intro z hz j
    have e : z j = ∑ t, v t j * dot (uhat α p t) z := by
      have h2 : ∀ k, ev j k * z k = ∑ t, v t j * (uhat α p t k * z k) := by
        intro k
        rw [hI (ev j) k]
        show (∑ t, α t * dot (v t) (ev j) * p t k) * z k = _
        rw [← sum_mul_right]
        exact sum_congr (fun t => by
          rw [dot_ev]
          show α t * v t j * p t k * z k = v t j * (α t * p t k * z k)
          ring)
      rw [← dot_ev_left z j]
      show ∑ k, ev j k * z k = _
      rw [sum_congr h2, sum_comm]
      exact sum_congr (fun t => sum_mul_left _ _)
    rw [e]
    exact sum_eq_zero (fun t => by rw [hz t, rmul_zero])
  obtain ⟨σ, a, hσ, hdual⟩ := info_set (uhat α p) hker
  have hασ : ∀ k, α (σ k) ≠ 0 := by
    intro k h
    have h1 := hdual k k
    rw [ite_eq_left rfl,
      dot_zero_of_left (fun j => by show α (σ k) * p (σ k) j = 0; rw [h, rzero_mul])] at h1
    exact Fld.one_ne_zero h1.symm
  have hN : ∀ s, α s = 0 → img σ s = false := by
    intro s hs
    cases e : img σ s with
    | false => rfl
    | true =>
      obtain ⟨k, hk⟩ := img_true e
      exact (hασ k (by rw [hk]; exact hs)).elim
  refine ⟨σ, a, hσ, hdual, hN, fun s hs h0 => ?_⟩
  have h1 := not_false_img hs
  rw [hN s h0] at h1
  exact Bool.noConfusion h1

theorem strassen_core {n r : Nat} (p v : Fin r → Fin n → F) (α β γ : Fin r → F)
    (X Y : Fin n → Fin n → F)
    (hI : ∀ x i, x i = act α p v x i) (hX : ∀ x i, mv X x i = act β p v x i)
    (hY : ∀ x i, mv Y x i = act γ p v x i) :
    ∃ J : Fin r → Bool, cnt J + n ≤ r ∧ ∃ V1 V2 : Fin r → Fin n → F,
      ∀ x, vsum (InSpanM V1 J) (InSpanM V2 J) (fun i => mv X (mv Y x) i - mv Y (mv X x) i) := by
  obtain ⟨σ, a, hσ, hdual, _, hJ⟩ := norm_info hI
  refine ⟨fun s => !img σ s, cnt_not_img σ hσ, gen1 α β γ p X Y σ a, gen2 α γ p σ a, fun x => ?_⟩

  have LDQ : ∀ (d c : Fin r → F) (i : Fin n), Lf (uhat α p) (dg d (Qf (uhat α p) v c)) i
      = ∑ s, offI σ (Qf (uhat α p) v c) s * Lf (uhat α p) (dg d (phiV (uhat α p) σ a s)) i :=
    fun d c i => Lf_dg_lc _ d _ _ _ (kerL (uhat α p) σ a hσ hdual _ (LQ_zero hI c)) i
  refine ⟨fun i => (∑ t, dot (v t) x * (resc γ α t * mv X (p t) i - resc β α t * mv Y (p t) i))
      - Lf (uhat α p) (dg (hatc β α) (Qf (uhat α p) v (dg (hatc γ α) (Rf v x)))) i,
    fun i => (∑ t, (resc β α t * dot (v t) (Lf (uhat α p) (dg (hatc γ α) (Rf v x)))
        - resc γ α t * dot (v t) (Lf (uhat α p) (dg (hatc β α) (Rf v x)))) * p t i)
      + Lf (uhat α p) (dg (hatc γ α) (Qf (uhat α p) v (dg (hatc β α) (Rf v x)))) i, ?_, ?_, ?_⟩
  ·
    refine ⟨fun s => if α s = 0 then dot (v s) x
        else -(offI σ (Qf (uhat α p) v (dg (hatc γ α) (Rf v x))) s), fun s hs => ?_, fun i => ?_⟩
    · have h1 := not_false_img hs
      show (if α s = 0 then dot (v s) x else -(offI σ (Qf (uhat α p) v (dg (hatc γ α) (Rf v x))) s)) = 0
      rw [ite_eq_right (hJ s hs)]
      show -(if img σ s = true then 0 else _) = 0
      rw [ite_eq_left h1, rneg_zero]
    · show (∑ t, dot (v t) x * (resc γ α t * mv X (p t) i - resc β α t * mv Y (p t) i))
          - Lf (uhat α p) (dg (hatc β α) (Qf (uhat α p) v (dg (hatc γ α) (Rf v x)))) i = lc _ _ i
      rw [LDQ, ← sum_sub]
      refine sum_congr (fun s => ?_)
      show _ = (if α s = 0 then dot (v s) x
          else -(offI σ (Qf (uhat α p) v (dg (hatc γ α) (Rf v x))) s)) * gen1 α β γ p X Y σ a s i
      show _ = _ * (if α s = 0 then resc γ α s * mv X (p s) i - resc β α s * mv Y (p s) i
          else Lf (uhat α p) (dg (hatc β α) (phiV (uhat α p) σ a s)) i)
      cases fzero_em (α s) with
      | inl h0 =>
        rw [ite_eq_left h0, ite_eq_left h0, Lf_phi_zero α p σ a _ h0 i]
        ring
      | inr h0 =>
        rw [ite_eq_right h0, ite_eq_right h0, resc_zero γ α h0, resc_zero β α h0]
        ring
  ·
    refine ⟨fun s => if α s = 0 then (resc β α s * dot (v s) (Lf (uhat α p) (dg (hatc γ α) (Rf v x)))
        - resc γ α s * dot (v s) (Lf (uhat α p) (dg (hatc β α) (Rf v x))))
        else offI σ (Qf (uhat α p) v (dg (hatc β α) (Rf v x))) s, fun s hs => ?_, fun i => ?_⟩
    · have h1 := not_false_img hs
      show (if α s = 0 then _ else offI σ (Qf (uhat α p) v (dg (hatc β α) (Rf v x))) s) = 0
      rw [ite_eq_right (hJ s hs)]
      show (if img σ s = true then 0 else _) = 0
      rw [ite_eq_left h1]
    · show (∑ t, (resc β α t * dot (v t) (Lf (uhat α p) (dg (hatc γ α) (Rf v x)))
            - resc γ α t * dot (v t) (Lf (uhat α p) (dg (hatc β α) (Rf v x)))) * p t i)
          + Lf (uhat α p) (dg (hatc γ α) (Qf (uhat α p) v (dg (hatc β α) (Rf v x)))) i = lc _ _ i
      rw [LDQ, ← sum_add]
      refine sum_congr (fun s => ?_)
      show _ = (if α s = 0 then (resc β α s * dot (v s) (Lf (uhat α p) (dg (hatc γ α) (Rf v x)))
          - resc γ α s * dot (v s) (Lf (uhat α p) (dg (hatc β α) (Rf v x))))
          else offI σ (Qf (uhat α p) v (dg (hatc β α) (Rf v x))) s) * gen2 α γ p σ a s i
      show _ = _ * (if α s = 0 then p s i
          else Lf (uhat α p) (dg (hatc γ α) (phiV (uhat α p) σ a s)) i)
      cases fzero_em (α s) with
      | inl h0 =>
        rw [ite_eq_left h0, ite_eq_left h0, Lf_phi_zero α p σ a _ h0 i]
        ring
      | inr h0 =>
        rw [ite_eq_right h0, ite_eq_right h0, resc_zero γ α h0, resc_zero β α h0]
        ring
  ·
    intro i
    have hYx : ∀ j, mv Y x j = Lf (uhat α p) (dg (hatc γ α) (Rf v x)) j + act (resc γ α) p v x j :=
      fun j => (hY x j).trans (act_split α γ p v x j)
    have hXx : ∀ j, mv X x j = Lf (uhat α p) (dg (hatc β α) (Rf v x)) j + act (resc β α) p v x j :=
      fun j => (hX x j).trans (act_split α β p v x j)
    have e1 : mv X (mv Y x) i = mv X (Lf (uhat α p) (dg (hatc γ α) (Rf v x))) i
        + mv X (act (resc γ α) p v x) i := (mv_congr X hYx i).trans (mv_add X _ _ i)
    have e2 : mv Y (mv X x) i = mv Y (Lf (uhat α p) (dg (hatc β α) (Rf v x))) i
        + mv Y (act (resc β α) p v x) i := (mv_congr Y hXx i).trans (mv_add Y _ _ i)
    have e3 := (hX (Lf (uhat α p) (dg (hatc γ α) (Rf v x))) i).trans
      (act_split α β p v (Lf (uhat α p) (dg (hatc γ α) (Rf v x))) i)
    have e4 := (hY (Lf (uhat α p) (dg (hatc β α) (Rf v x))) i).trans
      (act_split α γ p v (Lf (uhat α p) (dg (hatc β α) (Rf v x))) i)
    have e5 := comp_S (uhat α p) v (hatc β α) (hatc γ α) x i
    have e6 := peel1 X Y p v (resc β α) (resc γ α) x i
    have e7 := peel2 p v (resc β α) (resc γ α) (Lf (uhat α p) (dg (hatc γ α) (Rf v x)))
      (Lf (uhat α p) (dg (hatc β α) (Rf v x))) i
    show mv X (mv Y x) i - mv Y (mv X x) i
      = ((∑ t, dot (v t) x * (resc γ α t * mv X (p t) i - resc β α t * mv Y (p t) i))
          - Lf (uhat α p) (dg (hatc β α) (Qf (uhat α p) v (dg (hatc γ α) (Rf v x)))) i)
        + ((∑ t, (resc β α t * dot (v t) (Lf (uhat α p) (dg (hatc γ α) (Rf v x)))
              - resc γ α t * dot (v t) (Lf (uhat α p) (dg (hatc β α) (Rf v x)))) * p t i)
          + Lf (uhat α p) (dg (hatc γ α) (Qf (uhat α p) v (dg (hatc β α) (Rf v x)))) i)
    rw [e1, e2, e3, e4, ← e6, ← e7]
    have e8 : ∀ a1 a2 b1 b2 c1 c2 d1 d2 : F, a1 - a2 = d1 - d2 →
        (a1 + c1) + b1 - ((a2 + c2) + b2) = (b1 - b2 - d2) + ((c1 - c2) + d1) := by
      intro a1 a2 b1 b2 c1 c2 d1 d2 h
      have h' : a1 = a2 + (d1 - d2) := by rw [← h]; ring
      rw [h']
      ring
    exact e8 _ _ _ _ _ _ _ _ e5

theorem strassen_span {n r : Nat} (p v : Fin r → Fin n → F) (α β γ : Fin r → F)
    (X Y : Fin n → Fin n → F)
    (hI : ∀ x i, x i = act α p v x i) (hX : ∀ x i, mv X x i = act β p v x i)
    (hY : ∀ x i, mv Y x i = act γ p v x i) :
    ∃ J : Fin r → Bool, cnt J + n ≤ r ∧ SpanBy (imgM (cmt X Y)) (cnt J + cnt J) := by
  obtain ⟨J, hJ, V1, V2, hV⟩ := strassen_core p v α β γ X Y hI hX hY
  refine ⟨J, hJ, spanBy_sub (fun y hy => ?_) (spanBy_add (spanBy_mask V1 J) (spanBy_mask V2 J))⟩
  obtain ⟨c, hc⟩ := hy
  obtain ⟨y1, y2, h1, h2, h3⟩ := hV c
  exact ⟨y1, y2, h1, h2, fun i => (hc i).trans ((mv_cmt X Y c i).trans (h3 i))⟩

theorem ceil_half {n ρ r : Nat} (h : 2 * n + ρ ≤ 2 * r) : n + (ρ + 1) / 2 ≤ r := by
  obtain ⟨m, _, e⟩ := div_spec (ρ + 1) 2 (by decide)
  have e' : 2 * ((ρ + 1) / 2) ≤ ρ + 1 := by
    have h0 : 2 * ((ρ + 1) / 2) ≤ 2 * ((ρ + 1) / 2) + m := Nat.le_add_right _ _
    rw [← e] at h0
    exact h0
  cases Nat.lt_or_ge r (n + (ρ + 1) / 2) with
  | inr h' => exact h'
  | inl h' =>
    exfalso
    lin [n, ρ, r, (ρ + 1) / 2] using h, e', h', h'

theorem strassen_bound_core {n r : Nat} (p v : Fin r → Fin n → F) (α β γ : Fin r → F)
    (X Y : Fin n → Fin n → F)
    (hI : ∀ x i, x i = act α p v x i) (hX : ∀ x i, mv X x i = act β p v x i)
    (hY : ∀ x i, mv Y x i = act γ p v x i) {ρ : Nat} (hρ : DimGE (imgM (cmt X Y)) ρ) :
    2 * n + ρ ≤ 2 * r ∧ n + (ρ + 1) / 2 ≤ r := by
  obtain ⟨J, hJ, hS⟩ := strassen_span p v α β γ X Y hI hX hY
  have h1 := hρ _ hS
  have h2 : 2 * n + ρ ≤ 2 * r := by lin [n, ρ, r, cnt J] using h1, hJ, hJ
  exact ⟨h2, ceil_half h2⟩

def slT {n m p : Nat} (S : Fin p → Fin n → Fin m → F) : Fin n → Fin m → Fin p → F := fun i j k => S k i j

def cmb {n p : Nat} (g : Fin p → F) (S : Fin p → Fin n → Fin n → F) : Fin n → Fin n → F :=
  fun i j => ∑ l, g l * S l i j

def T3 {n : Nat} (A B C : Fin n → Fin n → F) : Fin n → Fin n → Fin 3 → F :=
  fun i j k => if k.val = 0 then A i j else if k.val = 1 then B i j else C i j

theorem slice_of_decomp {n m p r : Nat} {T : Fin n → Fin m → Fin p → F} {u : Fin r → Fin n → F}
    {v : Fin r → Fin m → F} {w : Fin r → Fin p → F} (h : Decomp (bil T) u v w)
    (i : Fin n) (j : Fin m) (k : Fin p) : T i j k = ∑ t, u t i * v t j * w t k := by
  rw [← bil_ev T i j k, h (ev i) (ev j) k]
  exact sum_congr (fun t => by rw [dot_ev, dot_ev])

theorem mv_of_slice {n r : Nat} (B : Fin n → Fin n → F) (u v : Fin r → Fin n → F) (β : Fin r → F)
    (hB : ∀ i j, B i j = ∑ t, u t i * v t j * β t) (x : Fin n → F) (k : Fin n) :
    mv B x k = act β u v x k := by
  show ∑ j, B k j * x j = _
  have e1 : ∀ j, B k j * x j = ∑ t, β t * u t k * (v t j * x j) := by
    intro j
    rw [hB k j, ← sum_mul_right]
    exact sum_congr (fun t => by ring)
  rw [sum_congr e1, sum_comm]
  refine sum_congr (fun t => ?_)
  rw [sum_mul_left]
  show β t * u t k * dot (v t) x = β t * dot (v t) x * u t k
  ring

theorem act_of_slice {n r : Nat} (A' B : Fin n → Fin n → F) (u v : Fin r → Fin n → F) (β : Fin r → F)
    (hB : ∀ i j, B i j = ∑ t, u t i * v t j * β t) (x : Fin n → F) (i : Fin n) :
    mv (mm A' B) x i = act β (fun t => mv A' (u t)) v x i := by
  rw [mv_mm]
  exact (mv_congr A' (mv_of_slice B u v β hB x) i).trans (mv_lin A' (fun t => β t * dot (v t) x) u i)

theorem cmb_slice {n p r : Nat} (g : Fin p → F) (S : Fin p → Fin n → Fin n → F) (u v : Fin r → Fin n → F)
    (w : Fin r → Fin p → F) (hS : ∀ l i j, S l i j = ∑ t, u t i * v t j * w t l) (i j : Fin n) :
    cmb g S i j = ∑ t, u t i * v t j * (∑ l, g l * w t l) := by
  show ∑ l, g l * S l i j = _
  have e1 : ∀ l, g l * S l i j = ∑ t, u t i * v t j * (g l * w t l) := by
    intro l
    rw [hS l i j, ← sum_mul_left]
    exact sum_congr (fun t => by ring)
  rw [sum_congr e1, sum_comm]
  exact sum_congr (fun t => sum_mul_left _ _)

theorem strassen_of_slices {n r : Nat} (A B C A' : Fin n → Fin n → F) (u v : Fin r → Fin n → F)
    (α β γ : Fin r → F) (hAs : ∀ i j, A i j = ∑ t, u t i * v t j * α t)
    (hBs : ∀ i j, B i j = ∑ t, u t i * v t j * β t) (hCs : ∀ i j, C i j = ∑ t, u t i * v t j * γ t)
    (hA : ∀ i j, mm A' A i j = idM n i j) {ρ : Nat}
    (hρ : DimGE (imgM (cmt (mm A' B) (mm A' C))) ρ) :
    2 * n + ρ ≤ 2 * r ∧ n + (ρ + 1) / 2 ≤ r := by
  have hI : ∀ x i, x i = act α (fun t => mv A' (u t)) v x i := fun x i =>
    (mv_id x i).symm.trans ((dot_congr (fun j => (hA i j).symm) (fun _ => rfl)).trans
      (act_of_slice A' A u v α hAs x i))
  exact strassen_bound_core (fun t => mv A' (u t)) v α β γ (mm A' B) (mm A' C) hI
    (act_of_slice A' B u v β hBs) (act_of_slice A' C u v γ hCs) hρ

theorem strassen_general {n p r : Nat} (S : Fin p → Fin n → Fin n → F) (g0 g1 g2 : Fin p → F)
    (A' : Fin n → Fin n → F) (hA : ∀ i j, mm A' (cmb g0 S) i j = idM n i j)
    (hR : BilinRankLE (bil (slT S)) r) {ρ : Nat}
    (hρ : DimGE (imgM (cmt (mm A' (cmb g1 S)) (mm A' (cmb g2 S)))) ρ) :
    2 * n + ρ ≤ 2 * r ∧ n + (ρ + 1) / 2 ≤ r := by
  obtain ⟨u, v, w, hd⟩ := hR
  have hS : ∀ l i j, S l i j = ∑ t, u t i * v t j * w t l := fun l i j => slice_of_decomp hd i j l
  exact strassen_of_slices (cmb g0 S) (cmb g1 S) (cmb g2 S) A' u v _ _ _
    (cmb_slice g0 S u v w hS) (cmb_slice g1 S u v w hS) (cmb_slice g2 S u v w hS) hA hρ

theorem strassen_three {n r : Nat} (A B C A' : Fin n → Fin n → F) (hA : ∀ i j, mm A' A i j = idM n i j)
    (hR : BilinRankLE (bil (T3 A B C)) r) {ρ : Nat}
    (hρ : DimGE (imgM (cmt (mm A' B) (mm A' C))) ρ) :
    2 * n + ρ ≤ 2 * r ∧ n + (ρ + 1) / 2 ≤ r := by
  obtain ⟨u, v, w, hd⟩ := hR
  have k0 : 0 < 3 := by decide
  have k₁ : 1 < 3 := by decide
  have k2 : 2 < 3 := by decide
  refine strassen_of_slices A B C A' u v (fun t => w t ⟨0, k0⟩) (fun t => w t ⟨1, k₁⟩)
    (fun t => w t ⟨2, k2⟩) (fun i j => ?_) (fun i j => ?_) (fun i j => ?_) hA hρ
  · have h := slice_of_decomp hd i j ⟨0, k0⟩
    rw [show T3 A B C i j ⟨0, k0⟩ = A i j from ite_eq_left rfl] at h
    exact h
  · have h := slice_of_decomp hd i j ⟨1, k₁⟩
    rw [show T3 A B C i j ⟨1, k₁⟩ = B i j from
      (ite_eq_right (by decide : ¬ (1 = 0))).trans (ite_eq_left rfl)] at h
    exact h
  · have h := slice_of_decomp hd i j ⟨2, k2⟩
    rw [show T3 A B C i j ⟨2, k2⟩ = C i j from
      (ite_eq_right (by decide : ¬ (2 = 0))).trans (ite_eq_right (by decide : ¬ (2 = 1)))] at h
    exact h

theorem strassen_three_inv {n r : Nat} (A B C A' : Fin n → Fin n → F)
    (hA : ∀ i j, mm A' A i j = idM n i j) (hA2 : ∀ i j, mm A A' i j = idM n i j)
    (hR : BilinRankLE (bil (T3 A B C)) r) {ρ : Nat}
    (hρ : DimGE (imgM (fun i j => mm (mm B A') C i j - mm (mm C A') B i j)) ρ) :
    2 * n + ρ ≤ 2 * r ∧ n + (ρ + 1) / 2 ≤ r := by
  refine strassen_three A B C A' hA hR (fun j hj => hρ j ?_)
  refine spanBy_sub (fun y hy => ?_) (spanBy_image (isLin_mv A) hj)
  obtain ⟨c, hc⟩ := hy
  refine ⟨mv (cmt (mm A' B) (mm A' C)) c, ⟨c, fun _ => rfl⟩, fun i => ?_⟩
  have hAA : ∀ (z : Fin n → F) (i : Fin n), mv A (mv A' z) i = z i := fun z i =>
    (mv_mm A A' z i).symm.trans ((dot_congr (fun j => hA2 i j) (fun _ => rfl)).trans (mv_id z i))
  have hL : ∀ (P : Fin n → Fin n → F) (z : Fin n → F) (i : Fin n), mv A (mv (mm A' P) z) i = mv P z i :=
    fun P z i => (mv_congr A (fun j => mv_mm A' P z j) i).trans (hAA (mv P z) i)
  have eL : y i = mv B (mv A' (mv C c)) i - mv C (mv A' (mv B c)) i := by
    rw [hc i, mv_msub, mv_mm (mm B A') C c i, mv_mm B A' (mv C c) i, mv_mm (mm C A') B c i,
      mv_mm C A' (mv B c) i]
  have eR : mv A (mv (cmt (mm A' B) (mm A' C)) c) i
      = mv B (mv A' (mv C c)) i - mv C (mv A' (mv B c)) i := by
    rw [mv_congr A (fun j => mv_cmt (mm A' B) (mm A' C) c j) i, mv_sub, hL B, hL C,
      mv_congr B (fun j => mv_mm A' C c j) i, mv_congr C (fun j => mv_mm A' B c j) i]
  exact eL.trans eR.symm

end

end LocalAlgebraRank.PencilKit
