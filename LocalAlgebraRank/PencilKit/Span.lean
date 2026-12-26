import LocalAlgebraRank.ReindexKit.Kit
import LocalAlgebraRank.MatrixKit.Tools

/-!
# `LocalAlgebraRank.PencilKit.Span`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.PencilKit
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [FieldOps F] [Fld F]

def lc {n J : Nat} (c : Fin J → F) (a : Fin J → Fin n → F) : Fin n → F := fun i => ∑ t, c t * a t i

def InSpan {n J : Nat} (a : Fin J → Fin n → F) (y : Fin n → F) : Prop :=
  ∃ c : Fin J → F, ∀ i, y i = lc c a i

def InSpanM {n J : Nat} (a : Fin J → Fin n → F) (S : Fin J → Bool) (y : Fin n → F) : Prop :=
  ∃ c : Fin J → F, (∀ t, S t = false → c t = 0) ∧ ∀ i, y i = lc c a i

def SpanBy {n : Nat} (V : (Fin n → F) → Prop) (j : Nat) : Prop :=
  ∃ a : Fin j → Fin n → F, ∀ x, V x → InSpan a x

def DimGE {n : Nat} (V : (Fin n → F) → Prop) (ρ : Nat) : Prop := ∀ j, SpanBy V j → ρ ≤ j

def Indep {n m : Nat} (y : Fin m → Fin n → F) : Prop :=
  ∀ c : Fin m → F, (∀ i, lc c y i = 0) → ∀ l, c l = 0

def imgM {n D : Nat} (A : Fin n → Fin D → F) (x : Fin n → F) : Prop :=
  ∃ c : Fin D → F, ∀ i, x i = mv A c i

structure IsLin {n : Nat} (P : (Fin n → F) → Fin n → F) : Prop where
  congr : ∀ x x' : Fin n → F, (∀ i, x i = x' i) → ∀ i, P x i = P x' i
  lin : ∀ (J : Nat) (c : Fin J → F) (a : Fin J → Fin n → F) (i : Fin n),
    P (lc c a) i = ∑ t, c t * P (a t) i

theorem isLin_mv {n : Nat} (A : Fin n → Fin n → F) : IsLin (mv A) where
  congr := fun _ _ h i => mv_congr A h i
  lin := fun _ c a i => mv_lin A c a i

theorem lc_congr {n J : Nat} {c c' : Fin J → F} {a a' : Fin J → Fin n → F} (hc : ∀ t, c t = c' t)
    (ha : ∀ t i, a t i = a' t i) (i : Fin n) : lc c a i = lc c' a' i :=
  sum_congr (fun t => by rw [hc t, ha t i])

theorem lc_zero {n J : Nat} {c : Fin J → F} (a : Fin J → Fin n → F) (hc : ∀ t, c t = 0) (i : Fin n) :
    lc c a i = 0 :=
  sum_eq_zero (fun t => by rw [hc t, rzero_mul])

theorem lc_add {n J : Nat} (c c' : Fin J → F) (a : Fin J → Fin n → F) (i : Fin n) :
    lc (fun t => c t + c' t) a i = lc c a i + lc c' a i := by
  show ∑ t, (c t + c' t) * a t i = ∑ t, c t * a t i + ∑ t, c' t * a t i
  rw [← sum_add]
  exact sum_congr (fun t => by ring)

theorem lc_smul {n J : Nat} (k : F) (c : Fin J → F) (a : Fin J → Fin n → F) (i : Fin n) :
    lc (fun t => k * c t) a i = k * lc c a i := by
  show ∑ t, (k * c t) * a t i = k * ∑ t, c t * a t i
  rw [← sum_mul_left]
  exact sum_congr (fun t => CRing.mul_assoc _ _ _)

theorem lc_lc {n m J : Nat} (d : Fin m → F) (c : Fin m → Fin J → F) (a : Fin J → Fin n → F) (i : Fin n) :
    ∑ l, d l * lc (c l) a i = lc (fun t => ∑ l, d l * c l t) a i :=
  sum_assoc2 d c (fun t => a t i)

theorem lc_ev {n J : Nat} (a : Fin J → Fin n → F) (t : Fin J) (i : Fin n) :
    lc (fun t' => if t' = t then 1 else 0) a i = a t i := by
  refine (sum_congr (fun t' => ?_)).trans (sum_ite_eq t (fun t' => a t' i))
  show (if t' = t then (1 : F) else 0) * a t' i = if t' = t then a t' i else 0
  by_cases e : t' = t
  · rw [ite_eq_left e, ite_eq_left e, CRing.one_mul]
  · rw [ite_eq_right e, ite_eq_right e, rzero_mul]

theorem inSpan_congr {n J : Nat} {a : Fin J → Fin n → F} {x y : Fin n → F} (h : ∀ i, x i = y i)
    (hx : InSpan a x) : InSpan a y := by
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, fun i => (h i).symm.trans (hc i)⟩

theorem inSpan_zero {n J : Nat} (a : Fin J → Fin n → F) : InSpan a (fun _ => 0) :=
  ⟨fun _ => 0, fun i => (lc_zero a (fun _ => rfl) i).symm⟩

theorem inSpan_gen {n J : Nat} (a : Fin J → Fin n → F) (t : Fin J) : InSpan a (a t) :=
  ⟨fun t' => if t' = t then 1 else 0, fun i => (lc_ev a t i).symm⟩

theorem inSpan_add {n J : Nat} {a : Fin J → Fin n → F} {x y : Fin n → F} (hx : InSpan a x)
    (hy : InSpan a y) : InSpan a (fun i => x i + y i) := by
  obtain ⟨c, hc⟩ := hx
  obtain ⟨c', hc'⟩ := hy
  exact ⟨fun t => c t + c' t, fun i => by rw [lc_add, ← hc i, ← hc' i]⟩

theorem inSpan_smul {n J : Nat} {a : Fin J → Fin n → F} (k : F) {x : Fin n → F} (hx : InSpan a x) :
    InSpan a (fun i => k * x i) := by
  obtain ⟨c, hc⟩ := hx
  exact ⟨fun t => k * c t, fun i => by rw [lc_smul, ← hc i]⟩

theorem inSpan_lc {n m J : Nat} {a : Fin J → Fin n → F} (d : Fin m → F) {b : Fin m → Fin n → F}
    (hb : ∀ l, InSpan a (b l)) : InSpan a (lc d b) := by
  obtain ⟨c, hc⟩ := fin_choice hb
  refine ⟨fun t => ∑ l, d l * c l t, fun i => ?_⟩
  show ∑ l, d l * b l i = _
  rw [sum_congr (fun l => by rw [hc l i])]
  exact lc_lc d c a i

theorem inSpan_trans {n J K : Nat} {a : Fin J → Fin n → F} {b : Fin K → Fin n → F}
    (hab : ∀ t, InSpan b (a t)) {y : Fin n → F} (hy : InSpan a y) : InSpan b y := by
  obtain ⟨c, hc⟩ := hy
  exact inSpan_congr (fun i => (hc i).symm) (inSpan_lc c hab)

theorem inSpanM_congr {n J : Nat} {a : Fin J → Fin n → F} {S : Fin J → Bool} {x y : Fin n → F}
    (h : ∀ i, x i = y i) (hx : InSpanM a S x) : InSpanM a S y := by
  obtain ⟨c, hc0, hc⟩ := hx
  exact ⟨c, hc0, fun i => (h i).symm.trans (hc i)⟩

theorem inSpanM_zero {n J : Nat} (a : Fin J → Fin n → F) (S : Fin J → Bool) : InSpanM a S (fun _ => 0) :=
  ⟨fun _ => 0, fun _ _ => rfl, fun i => (lc_zero a (fun _ => rfl) i).symm⟩

theorem inSpanM_gen {n J : Nat} (a : Fin J → Fin n → F) (S : Fin J → Bool) {t : Fin J} (ht : S t = true) :
    InSpanM a S (a t) := by
  refine ⟨fun t' => if t' = t then 1 else 0, fun t' h => ?_, fun i => (lc_ev a t i).symm⟩
  have hne : t' ≠ t := fun e => by rw [e, ht] at h; exact Bool.noConfusion h
  exact ite_eq_right hne

theorem inSpanM_lc {n m J : Nat} {a : Fin J → Fin n → F} {S : Fin J → Bool} (d : Fin m → F)
    {b : Fin m → Fin n → F} (hb : ∀ l, InSpanM a S (b l)) : InSpanM a S (lc d b) := by
  obtain ⟨c, hc⟩ := fin_choice hb
  refine ⟨fun t => ∑ l, d l * c l t, fun t ht => ?_, fun i => ?_⟩
  · exact sum_eq_zero (fun l => by rw [(hc l).1 t ht, rmul_zero])
  · show ∑ l, d l * b l i = _
    rw [sum_congr (fun l => by rw [(hc l).2 i])]
    exact lc_lc d c a i

theorem inSpanM_add {n J : Nat} {a : Fin J → Fin n → F} {S : Fin J → Bool} {x y : Fin n → F}
    (hx : InSpanM a S x) (hy : InSpanM a S y) : InSpanM a S (fun i => x i + y i) := by
  obtain ⟨c, hc0, hc⟩ := hx
  obtain ⟨c', hc0', hc'⟩ := hy
  refine ⟨fun t => c t + c' t, fun t ht => ?_, fun i => by rw [lc_add, ← hc i, ← hc' i]⟩
  show c t + c' t = 0
  rw [hc0 t ht, hc0' t ht, CRing.zero_add]

theorem inSpanM_smul {n J : Nat} {a : Fin J → Fin n → F} {S : Fin J → Bool} (k : F) {x : Fin n → F}
    (hx : InSpanM a S x) : InSpanM a S (fun i => k * x i) := by
  obtain ⟨c, hc0, hc⟩ := hx
  refine ⟨fun t => k * c t, fun t ht => ?_, fun i => by rw [lc_smul, ← hc i]⟩
  show k * c t = 0
  rw [hc0 t ht, rmul_zero]

theorem inSpan_of_M {n J : Nat} {a : Fin J → Fin n → F} {S : Fin J → Bool} {x : Fin n → F}
    (hx : InSpanM a S x) : InSpan a x := by
  obtain ⟨c, _, hc⟩ := hx
  exact ⟨c, hc⟩

theorem spanBy_sub {n j : Nat} {V W : (Fin n → F) → Prop} (h : ∀ x, V x → W x) (hW : SpanBy W j) :
    SpanBy V j := by
  obtain ⟨a, ha⟩ := hW
  exact ⟨a, fun x hx => ha x (h x hx)⟩

theorem spanBy_span {n J : Nat} (a : Fin J → Fin n → F) : SpanBy (InSpan a) J := ⟨a, fun _ h => h⟩

theorem spanBy_succ {n j : Nat} {V : (Fin n → F) → Prop} (h : SpanBy V j) : SpanBy V (j+1) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨fcons (fun _ => 0) a, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := ha x hx
  refine ⟨fcons 0 c, fun i => ?_⟩
  show x i = 0 * 0 + lc c a i
  rw [rzero_mul, CRing.zero_add]
  exact hc i

theorem spanBy_mono {n j j' : Nat} {V : (Fin n → F) → Prop} (h : SpanBy V j) (hj : j ≤ j') :
    SpanBy V j' := by
  obtain ⟨d, rfl⟩ := Nat.le.dest hj
  clear hj
  induction d with
  | zero => exact h
  | succ d ih => exact spanBy_succ ih

theorem lc_fapp {n J K : Nat} (c : Fin J → F) (c' : Fin K → F) (a : Fin J → Fin n → F)
    (b : Fin K → Fin n → F) (i : Fin n) : lc (fapp c c') (fapp a b) i = lc c a i + lc c' b i := by
  show ∑ t, fapp c c' t * fapp a b t i = ∑ t, c t * a t i + ∑ t, c' t * b t i
  refine (sum_cn (fun t => fapp c c' t * fapp a b t i)).trans ?_
  have e1 : ∀ t, fapp c c' (Fin.castAdd K t) * fapp a b (Fin.castAdd K t) i = c t * a t i :=
    fun t => by rw [fapp_left, fapp_left]
  have e2 : ∀ t, fapp c c' (Fin.natAdd J t) * fapp a b (Fin.natAdd J t) i = c' t * b t i :=
    fun t => by rw [fapp_right, fapp_right]
  rw [sum_congr e1, sum_congr e2]

def vsum {n : Nat} (V W : (Fin n → F) → Prop) (x : Fin n → F) : Prop :=
  ∃ y z, V y ∧ W z ∧ ∀ i, x i = y i + z i

theorem spanBy_add {n j j' : Nat} {V W : (Fin n → F) → Prop} (hV : SpanBy V j) (hW : SpanBy W j') :
    SpanBy (vsum V W) (j + j') := by
  obtain ⟨a, ha⟩ := hV
  obtain ⟨b, hb⟩ := hW
  refine ⟨fapp a b, fun x hx => ?_⟩
  obtain ⟨y, z, hy, hz, hx⟩ := hx
  obtain ⟨c, hc⟩ := ha y hy
  obtain ⟨c', hc'⟩ := hb z hz
  exact ⟨fapp c c', fun i => by rw [lc_fapp, hx i, hc i, hc' i]⟩

theorem spanBy_mask_aux {n : Nat} : ∀ {J : Nat} (a : Fin J → Fin n → F) (S : Fin J → Bool),
    ∃ q, q ≤ cnt S ∧ ∃ b : Fin q → Fin n → F, ∀ y, InSpanM a S y → InSpan b y
  | 0, _, _ => ⟨0, Nat.le_refl _, fun t => t.elim0, fun _ hy => by
      obtain ⟨_, _, hc⟩ := hy
      exact ⟨fun t => t.elim0, fun i => (hc i).trans rfl⟩⟩
  | J+1, a, S => by
    obtain ⟨q, hq, b, hb⟩ := spanBy_mask_aux (fun t => a t.succ) (fun t => S t.succ)
    have hcs : cnt S = bnat (S fz) + cnt (fun t => S t.succ) := cnt_succ S
    cases e : S fz with
    | false =>
      refine ⟨q, ?_, b, fun y hy => ?_⟩
      · rw [hcs, e]
        show q ≤ 0 + cnt (fun t => S t.succ)
        rw [Nat.zero_add]; exact hq
      · obtain ⟨c, hc0, hc⟩ := hy
        apply hb
        refine ⟨fun t => c t.succ, fun t ht => hc0 t.succ ht, fun i => ?_⟩
        rw [hc i]
        show c fz * a fz i + lc (fun t => c t.succ) (fun t => a t.succ) i = _
        rw [hc0 fz e, rzero_mul, CRing.zero_add]
    | true =>
      refine ⟨q+1, ?_, fcons (a fz) b, fun y hy => ?_⟩
      · rw [hcs, e]
        show q + 1 ≤ 1 + cnt (fun t => S t.succ)
        rw [Nat.add_comm 1]; exact Nat.succ_le_succ hq
      · obtain ⟨c, hc0, hc⟩ := hy
        obtain ⟨d, hd⟩ := hb (fun i => y i - c fz * a fz i)
          ⟨fun t => c t.succ, fun t ht => hc0 t.succ ht, fun i => by
            show y i - c fz * a fz i = _
            rw [hc i]
            show c fz * a fz i + lc (fun t => c t.succ) (fun t => a t.succ) i - c fz * a fz i = _
            ring⟩
        refine ⟨fcons (c fz) d, fun i => ?_⟩
        show y i = c fz * a fz i + lc d b i
        rw [← hd i]
        ring

theorem spanBy_mask {n J : Nat} (a : Fin J → Fin n → F) (S : Fin J → Bool) :
    SpanBy (InSpanM a S) (cnt S) := by
  obtain ⟨q, hq, b, hb⟩ := spanBy_mask_aux a S
  exact spanBy_mono ⟨b, hb⟩ hq

def vimg {n : Nat} (P : (Fin n → F) → Fin n → F) (V : (Fin n → F) → Prop) (x : Fin n → F) : Prop :=
  ∃ x', V x' ∧ ∀ i, x i = P x' i

theorem spanBy_image {n j : Nat} {P : (Fin n → F) → Fin n → F} (hP : IsLin P) {V : (Fin n → F) → Prop}
    (hV : SpanBy V j) : SpanBy (vimg P V) j := by
  obtain ⟨a, ha⟩ := hV
  refine ⟨fun t => P (a t), fun x hx => ?_⟩
  obtain ⟨x', hx', hx⟩ := hx
  obtain ⟨c, hc⟩ := ha x' hx'
  exact ⟨c, fun i => by rw [hx i, hP.congr x' (lc c a) hc i, hP.lin]; rfl⟩

theorem steinitz {n m J : Nat} {y : Fin m → Fin n → F} {a : Fin J → Fin n → F} (hy : Indep y)
    (hs : ∀ l, InSpan a (y l)) : m ≤ J := by
  obtain ⟨c, hc⟩ := fin_choice hs
  cases Nat.lt_or_ge J m with
  | inr h => exact h
  | inl h =>
    exfalso
    obtain ⟨x, ⟨l0, hl0⟩, hx⟩ := exists_kernel (fun t l => c l t) h
    apply hl0
    apply hy x
    intro i
    show ∑ l, x l * y l i = 0
    rw [sum_congr (fun l => by rw [hc l i]), lc_lc]
    refine lc_zero a (fun t => ?_) i
    have e : dot (fun l => c l t) x = 0 := hx t
    refine Eq.trans ?_ e
    exact sum_congr (fun l => CRing.mul_comm _ _)

theorem dimGE_of_indep {n m : Nat} {V : (Fin n → F) → Prop} {y : Fin m → Fin n → F} (hy : Indep y)
    (hV : ∀ l, V (y l)) : DimGE V m := by
  intro j hj
  obtain ⟨a, ha⟩ := hj
  exact steinitz hy (fun l => ha (y l) (hV l))

theorem indep_of_dual {n m : Nat} {y : Fin m → Fin n → F} (w : Fin m → Fin n → F)
    (hw : ∀ k l, dot (w k) (y l) = if k = l then 1 else 0) : Indep y := by
  intro c hc k
  have h1 : dot (w k) (lc c y) = 0 := dot_zero_of hc
  have h2 : dot (w k) (lc c y) = c k := by
    show dot (w k) (fun i => ∑ l, c l * y l i) = c k
    rw [dot_lin]
    refine (sum_congr (fun l => ?_)).trans (sum_delta_r c k)
    rw [hw k l]
  exact h2.symm.trans h1

theorem dimGE_img_of_ker {n : Nat} (A : Fin n → Fin n → F)
    (hk : ∀ c : Fin n → F, (∀ i, mv A c i = 0) → ∀ j, c j = 0) : DimGE (imgM A) n := by
  have hind : Indep (fun j : Fin n => fun i : Fin n => A i j) := by
    intro c hc
    apply hk c
    intro i
    refine Eq.trans ?_ (hc i)
    exact sum_congr (fun j => CRing.mul_comm _ _)
  exact dimGE_of_indep hind (fun j => ⟨ev j, fun i => (mv_ev A j i).symm⟩)

theorem sum_img_of {r k : Nat} (σ : Fin k → Fin r) (hσ : ∀ a b, σ a = σ b → a = b) (f : Fin r → F) :
    ∑ t, (if img σ t = true then f t else 0) = ∑ l, f (σ l) := by
  have e1 : ∀ l, f (σ l) = ∑ t, (if t = σ l then f t else 0) := fun l => (sum_ite_eq (σ l) f).symm
  rw [sum_congr e1, sum_comm]
  refine sum_congr (fun t => ?_)
  cases e : img σ t with
  | true =>
    obtain ⟨l0, hl0⟩ := img_true e
    rw [ite_eq_left rfl]
    refine ((sum_single l0 _ (fun l hl => ?_)).trans ?_).symm
    · exact ite_eq_right (fun h => hl (hσ l l0 (h.symm.trans hl0.symm)))
    · exact ite_eq_left hl0.symm
  | false =>
    rw [ite_eq_right (fun h => Bool.noConfusion h)]
    exact (sum_eq_zero (fun l => ite_eq_right (fun h => img_false e l h.symm))).symm

theorem cnt_not_img {r k : Nat} (σ : Fin k → Fin r) (hσ : ∀ a b, σ a = σ b → a = b) :
    cnt (fun t => !img σ t) + k ≤ r := by
  have h1 := cnt_compl (img σ)
  have h2 := cnt_ge_of_inj (img σ) σ hσ (img_of σ)
  lin [cnt (img σ), cnt (fun t => !img σ t), k, r] using h1, h2

theorem elim_rel {n m J : Nat} (w : Fin J → Fin n → F) (β : Fin m → Fin J → F)
    (hβ : ∀ x : Fin m → F, (∀ t, ∑ l, x l * β l t = 0) → ∀ l, x l = 0)
    (hrel : ∀ l i, ∑ t, β l t * w t i = 0) :
    ∃ S : Fin J → Bool, cnt S + m ≤ J ∧ ∀ t, InSpanM w S (w t) := by
  have hu : ∀ x : Fin m → F, (∀ t, dot (fun l => β l t) x = 0) → ∀ l, x l = 0 := by
    intro x hx
    apply hβ x
    intro t
    refine Eq.trans ?_ (hx t)
    exact sum_congr (fun l => CRing.mul_comm _ _)
  obtain ⟨σ, a, hσ, hdual⟩ := info_set (fun t l => β l t) hu

  let γ : Fin m → Fin J → F := fun k t => ∑ l, a k l * β l t
  have hγσ : ∀ k k', γ k (σ k') = if k' = k then 1 else 0 := by
    intro k k'
    refine Eq.trans ?_ (hdual k' k)
    exact sum_congr (fun l => CRing.mul_comm _ _)
  have hγrel : ∀ k i, ∑ t, γ k t * w t i = 0 := by
    intro k i
    have e : ∑ t, γ k t * w t i = ∑ l, a k l * ∑ t, β l t * w t i := (sum_assoc2 (a k) β (fun t => w t i)).symm
    rw [e]
    exact sum_eq_zero (fun l => by rw [hrel l i, rmul_zero])
  refine ⟨fun t => !img σ t, cnt_not_img σ hσ, fun t => ?_⟩
  cases e : img σ t with
  | false =>
    exact inSpanM_gen w (fun t => !img σ t) (show (!img σ t) = true by rw [e]; rfl)
  | true =>
    obtain ⟨k, hk⟩ := img_true e
    refine ⟨fun t' => if img σ t' = true then 0 else -(γ k t'), fun t' ht' => ?_, fun i => ?_⟩
    · have ht2 : (!img σ t') = false := ht'
      have h1 : img σ t' = true := by
        cases e' : img σ t' with
        | true => rfl
        | false => rw [e'] at ht2; exact Bool.noConfusion (ht2 : true = false)
      exact ite_eq_left h1
    ·
      have hsplit : ∀ t', γ k t' * w t' i
          = (if img σ t' = true then γ k t' * w t' i else 0)
            + -((if img σ t' = true then 0 else -(γ k t')) * w t' i) := by
        intro t'
        cases img σ t' with
        | true => rw [ite_eq_left rfl, ite_eq_left rfl]; ring
        | false =>
          rw [ite_eq_right (fun h => Bool.noConfusion h), ite_eq_right (fun h => Bool.noConfusion h)]
          ring
      have h0 := hγrel k i
      rw [sum_congr hsplit, sum_add, sum_neg, sum_img_of σ hσ (fun t' => γ k t' * w t' i)] at h0
      have h2 : ∑ l, γ k (σ l) * w (σ l) i = w (σ k) i := by
        refine (sum_congr (fun l => by rw [hγσ k l])).trans ?_
        refine (sum_single k _ (fun l hl => by rw [ite_eq_right hl, rzero_mul])).trans ?_
        rw [ite_eq_left rfl, CRing.one_mul]
      rw [h2] at h0
      rw [← hk]
      have h3 := rneg_unique h0
      have h5 : - -(∑ t', (if img σ t' = true then 0 else -(γ k t')) * w t' i) = - - w (σ k) i :=
        congrArg (fun z => -z) h3
      rw [rneg_neg, rneg_neg] at h5
      exact h5.symm

theorem rn_step {n m j : Nat} {U : (Fin n → F) → Prop} {P : (Fin n → F) → Fin n → F} (hP : IsLin P)
    (hU : SpanBy U j) {y : Fin m → Fin n → F} (hy : Indep y) (hyU : ∀ l, U (y l))
    (hyP : ∀ l i, P (y l) i = 0) : m ≤ j ∧ SpanBy (vimg P U) (j - m) := by
  obtain ⟨a, ha⟩ := hU
  obtain ⟨β, hβ⟩ := fin_choice (fun l => ha (y l) (hyU l))

  have hβind : ∀ x : Fin m → F, (∀ t, ∑ l, x l * β l t = 0) → ∀ l, x l = 0 := by
    intro x hx
    apply hy x
    intro i
    show ∑ l, x l * y l i = 0
    rw [sum_congr (fun l => by rw [hβ l i]), lc_lc]
    exact lc_zero a hx i
  have hmj : m ≤ j := by
    have hind : Indep β := fun x hx => hβind x hx
    exact steinitz hind (fun l => ⟨β l, fun t => ev_expand (β l) t⟩)

  have hrel : ∀ l i, ∑ t, β l t * P (a t) i = 0 := by
    intro l i
    rw [← hP.lin j (β l) a i, ← hP.congr (y l) (lc (β l) a) (hβ l) i]
    exact hyP l i
  obtain ⟨S, hS, hSw⟩ := elim_rel (fun t => P (a t)) β hβind hrel
  refine ⟨hmj, ?_⟩
  have hsub : ∀ x, vimg P U x → InSpanM (fun t => P (a t)) S x := by
    intro x hx
    obtain ⟨x', hx', hx⟩ := hx
    obtain ⟨c, hc⟩ := ha x' hx'
    refine inSpanM_congr (fun i => ?_) (inSpanM_lc c hSw)
    rw [hx i, hP.congr x' (lc c a) hc i, hP.lin]
    rfl
  have hle : cnt S ≤ j - m := by
    obtain ⟨d, hd⟩ := Nat.le.dest hmj
    have e1 : j - m = d := by rw [← hd]; exact nadd_sub_cancel_left d m
    have hS' : cnt S + m ≤ m + d := by rw [hd]; exact hS
    rw [e1]
    lin [cnt S, m, d] using hS'
  exact spanBy_mono (spanBy_sub hsub (spanBy_mask _ S)) hle

theorem core_count {n m e : Nat} (U W : (Fin n → F) → Prop) {P : (Fin n → F) → Fin n → F}
    (hP : IsLin P) (hfin : ∃ D, SpanBy U D)
    (hUW : ∀ x, U x → ∃ w x', W w ∧ U x' ∧ ∀ i, x i = w i + P x' i) (hW : SpanBy W e)
    {y : Fin m → Fin n → F} (hy : Indep y) (hyU : ∀ l, U (y l)) (hyP : ∀ l i, P (y l) i = 0) :
    m ≤ e := by
  have step : ∀ k, SpanBy (vimg P U) k → SpanBy U (e + k) := by
    intro k hk
    refine spanBy_sub (fun x hx => ?_) (spanBy_add hW hk)
    obtain ⟨w, x', hw, hx', hx⟩ := hUW x hx
    exact ⟨w, fun i => P x' i, hw, ⟨x', hx', fun _ => rfl⟩, hx⟩
  have key : ∀ k, SpanBy (vimg P U) k → m ≤ e := by
    intro k
    induction k using nat_strong with
    | h k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := rn_step hP (step k hk) hy hyU hyP
      cases Nat.lt_or_ge e m with
      | inr h => exact h
      | inl h =>
        obtain ⟨d, hd⟩ := Nat.le.dest h
        obtain ⟨k', hk'⟩ := Nat.le.dest h1
        have e1 : e + k - m = k' := by
          rw [← hk']; exact nadd_sub_cancel_left k' m
        rw [e1] at h2
        have hlt : k' < k := by
          rw [← hd] at hk'
          lin [e, d, k, k'] using hk'
        exact ih k' hlt h2
  obtain ⟨D, hD⟩ := hfin
  exact key D (spanBy_image hP hD)

end

end LocalAlgebraRank.PencilKit
