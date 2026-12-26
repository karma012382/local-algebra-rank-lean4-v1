import LocalAlgebraRank.PencilKit.Strassen

/-!
# `LocalAlgebraRank.PencilKit.Kry`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.PencilKit
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [FieldOps F] [Fld F]

theorem isLin_add_lc {n q : Nat} {P : (Fin n → F) → Fin n → F} (hP : IsLin P) (y : Fin n → F)
    (c : Fin q → F) (a : Fin q → Fin n → F) (i : Fin n) :
    P (fun j => y j + lc c a j) i = P y i + ∑ t, c t * P (a t) i := by
  have e : ∀ j, (fun j => y j + lc c a j) j = lc (fcons 1 c) (fcons y a) j := by
    intro j
    show y j + lc c a j = 1 * y j + lc c a j
    rw [CRing.one_mul]
  rw [hP.congr _ _ e i, hP.lin]
  show 1 * P y i + ∑ t, c t * P (a t) i = _
  rw [CRing.one_mul]

theorem isLin_sub {n : Nat} {P : (Fin n → F) → Fin n → F} (hP : IsLin P) (a b : Fin n → F) (k : F)
    (i : Fin n) : P (fun j => a j - k * b j) i = P a i - k * P b i := by
  have e : ∀ j, (fun j => a j - k * b j) j
      = lc (fcons 1 (fcons (-k) (fun t : Fin 0 => t.elim0))) (fcons a (fcons b (fun t : Fin 0 => t.elim0))) j := by
    intro j
    show a j - k * b j = 1 * a j + ((-k) * b j + 0)
    ring
  rw [hP.congr _ _ e i, hP.lin]
  show 1 * P a i + ((-k) * P b i + 0) = _
  ring

theorem isLin_zero {n : Nat} {P : (Fin n → F) → Fin n → F} (hP : IsLin P) (i : Fin n) :
    P (fun _ => 0) i = 0 := by
  have e : ∀ j : Fin n, (fun _ => (0 : F)) j = lc (fun t : Fin 0 => t.elim0) (fun t : Fin 0 => t.elim0) j :=
    fun _ => rfl
  rw [hP.congr _ _ e i, hP.lin]
  rfl

theorem isLin_smul {n : Nat} {P : (Fin n → F) → Fin n → F} (hP : IsLin P) (k : F) (a : Fin n → F)
    (i : Fin n) : P (fun j => k * a j) i = k * P a i := by
  have e : ∀ j, (fun j => k * a j) j = lc (fcons k (fun t : Fin 0 => t.elim0)) (fcons a (fun t : Fin 0 => t.elim0)) j := by
    intro j
    show k * a j = k * a j + 0
    rw [radd_zero]
  rw [hP.congr _ _ e i, hP.lin]
  show k * P a i + 0 = _
  rw [radd_zero]

theorem isLin_sub' {n : Nat} {P : (Fin n → F) → Fin n → F} (hP : IsLin P) (a b : Fin n → F)
    (i : Fin n) : P (fun j => a j - b j) i = P a i - P b i := by
  have e : ∀ j, (fun j => a j - 1 * b j) j = (fun j => a j - b j) j :=
    fun j => by show a j - 1 * b j = a j - b j; rw [CRing.one_mul]
  rw [← hP.congr _ _ e i, isLin_sub hP a b 1 i, CRing.one_mul]

theorem isLin_lc2 {n r K : Nat} {P : (Fin n → F) → Fin n → F} (hP : IsLin P) (c : Fin r → Fin K → F)
    (b : Fin r → Fin K → Fin n → F) (i : Fin n) :
    P (fun j => ∑ t, ∑ k, c t k * b t k j) i = ∑ t, ∑ k, c t k * P (b t k) i := by
  have e : ∀ j, (fun j => ∑ t, ∑ k, c t k * b t k j) j
      = lc (fun _ => 1) (fun t => lc (c t) (b t)) j :=
    fun j => sum_congr (fun t => (CRing.one_mul _).symm)
  rw [hP.congr _ _ e i, hP.lin]
  exact sum_congr (fun t => by rw [CRing.one_mul, hP.lin])

def pw {n : Nat} (M : Fin n → Fin n → F) : Nat → (Fin n → F) → Fin n → F
  | 0, x => x
  | k+1, x => mv M (pw M k x)

def fpw (a : F) : Nat → F
  | 0 => 1
  | k+1 => a * fpw a k

def pe {n d : Nat} (M : Fin n → Fin n → F) (h : Fin d → F) (x : Fin n → F) : Fin n → F :=
  fun i => pw M d x i + ∑ l, h l * pw M l.val x i

def peval {d : Nat} (h : Fin d → F) (a : F) : F := fpw a d + ∑ l, h l * fpw a l.val

def nwt {n : Nat} (M : Fin n → Fin n → F) (c : Nat → F) : Nat → (Fin n → F) → Fin n → F
  | 0, x => x
  | j+1, x => fun i => mv M (nwt M c j x) i - c j * nwt M c j x i

theorem pw_congr {n : Nat} (M : Fin n → Fin n → F) :
    ∀ (k : Nat) {x x' : Fin n → F}, (∀ i, x i = x' i) → ∀ i, pw M k x i = pw M k x' i
  | 0, _, _, h => h
  | k+1, _, _, h => fun i => mv_congr M (pw_congr M k h) i

theorem pw_lc {n q : Nat} (M : Fin n → Fin n → F) :
    ∀ (k : Nat) (c : Fin q → F) (a : Fin q → Fin n → F) (i : Fin n),
      pw M k (lc c a) i = ∑ t, c t * pw M k (a t) i
  | 0, _, _, _ => rfl
  | k+1, c, a, i => by
    show mv M (pw M k (lc c a)) i = ∑ t, c t * mv M (pw M k (a t)) i
    rw [mv_congr M (pw_lc M k c a) i]
    exact mv_lin M c (fun t => pw M k (a t)) i

theorem isLin_pw {n : Nat} (M : Fin n → Fin n → F) (k : Nat) : IsLin (pw M k) :=
  ⟨fun _ _ h i => pw_congr M k h i, fun _ c a i => pw_lc M k c a i⟩

theorem pw_add {n : Nat} (M : Fin n → Fin n → F) (j : Nat) :
    ∀ (k : Nat) (x : Fin n → F) (i : Fin n), pw M (j + k) x i = pw M k (pw M j x) i
  | 0, _, _ => rfl
  | k+1, x, i => by
    show mv M (pw M (j + k) x) i = mv M (pw M k (pw M j x)) i
    exact mv_congr M (pw_add M j k x) i

theorem pw_comm {n : Nat} (M : Fin n → Fin n → F) (j k : Nat) (x : Fin n → F) (i : Fin n) :
    pw M j (pw M k x) i = pw M k (pw M j x) i := by
  rw [← pw_add M k j x i, ← pw_add M j k x i, Nat.add_comm]

theorem pe_congr {n d : Nat} (M : Fin n → Fin n → F) (h : Fin d → F) {x x' : Fin n → F}
    (hx : ∀ i, x i = x' i) (i : Fin n) : pe M h x i = pe M h x' i := by
  show pw M d x i + ∑ l, h l * pw M l.val x i = pw M d x' i + ∑ l, h l * pw M l.val x' i
  rw [pw_congr M d hx i]
  exact congrArg (HAdd.hAdd _) (sum_congr (fun l => by rw [pw_congr M l.val hx i]))

theorem isLin_pe {n d : Nat} (M : Fin n → Fin n → F) (h : Fin d → F) : IsLin (pe M h) := by
  refine ⟨fun _ _ hx i => pe_congr M h hx i, fun q c a i => ?_⟩
  show pw M d (lc c a) i + ∑ l, h l * pw M l.val (lc c a) i
    = ∑ t, c t * (pw M d (a t) i + ∑ l, h l * pw M l.val (a t) i)
  rw [pw_lc M d c a i]
  have e1 : ∑ l, h l * pw M l.val (lc c a) i = ∑ t, c t * ∑ l, h l * pw M l.val (a t) i := by
    have e2 : ∀ l : Fin d, h l * pw M l.val (lc c a) i = ∑ t, c t * (h l * pw M l.val (a t) i) := by
      intro l
      rw [pw_lc M l.val c a i, ← sum_mul_left]
      exact sum_congr (fun t => rmul_left_comm _ _ _)
    rw [sum_congr e2, sum_comm]
    exact sum_congr (fun t => sum_mul_left _ _)
  rw [e1, ← sum_add]
  exact sum_congr (fun t => (rmul_add _ _ _).symm)

theorem pe_pw_comm {n d : Nat} (M : Fin n → Fin n → F) (h : Fin d → F) (k : Nat) (x : Fin n → F)
    (i : Fin n) : pe M h (pw M k x) i = pw M k (pe M h x) i := by
  rw [show pw M k (pe M h x) i = pw M k (pw M d x) i + ∑ l, h l * pw M k (pw M l.val x) i from
    isLin_add_lc (isLin_pw M k) (pw M d x) h (fun l => pw M l.val x) i]
  show pw M d (pw M k x) i + ∑ l, h l * pw M l.val (pw M k x) i = _
  rw [pw_comm M d k x i]
  exact congrArg (HAdd.hAdd _) (sum_congr (fun l => by rw [pw_comm M l.val k x i]))

theorem nwt_congr {n : Nat} (M : Fin n → Fin n → F) (c : Nat → F) :
    ∀ (K : Nat) {x x' : Fin n → F}, (∀ i, x i = x' i) → ∀ i, nwt M c K x i = nwt M c K x' i
  | 0, _, _, h => h
  | K+1, _, _, h => fun i => by
    show mv M (nwt M c K _) i - c K * nwt M c K _ i = mv M (nwt M c K _) i - c K * nwt M c K _ i
    rw [mv_congr M (nwt_congr M c K h) i, nwt_congr M c K h i]

theorem nwt_lc {n q : Nat} (M : Fin n → Fin n → F) (c : Nat → F) :
    ∀ (K : Nat) (d : Fin q → F) (a : Fin q → Fin n → F) (i : Fin n),
      nwt M c K (lc d a) i = ∑ t, d t * nwt M c K (a t) i
  | 0, _, _, _ => rfl
  | K+1, d, a, i => by
    show mv M (nwt M c K (lc d a)) i - c K * nwt M c K (lc d a) i
      = ∑ t, d t * (mv M (nwt M c K (a t)) i - c K * nwt M c K (a t) i)
    rw [mv_congr M (nwt_lc M c K d a) i, nwt_lc M c K d a i]
    rw [mv_lin M d (fun t => nwt M c K (a t)) i, ← sum_mul_left, ← sum_sub]
    exact sum_congr (fun t => by ring)

theorem isLin_nwt {n : Nat} (M : Fin n → Fin n → F) (c : Nat → F) (K : Nat) : IsLin (nwt M c K) :=
  ⟨fun _ _ h i => nwt_congr M c K h i, fun _ d a i => nwt_lc M c K d a i⟩

theorem nwt_pe_comm {n d : Nat} (M : Fin n → Fin n → F) (h : Fin d → F) (c : Nat → F) :
    ∀ (K : Nat) (x : Fin n → F) (i : Fin n), pe M h (nwt M c K x) i = nwt M c K (pe M h x) i
  | 0, _, _ => rfl
  | K+1, x, i => by
    show pe M h (fun j => mv M (nwt M c K x) j - c K * nwt M c K x j) i
      = mv M (nwt M c K (pe M h x)) i - c K * nwt M c K (pe M h x) i
    rw [isLin_sub (isLin_pe M h) (mv M (nwt M c K x)) (nwt M c K x) (c K) i]
    have e1 : pe M h (mv M (nwt M c K x)) i = mv M (pe M h (nwt M c K x)) i :=
      pe_pw_comm M h 1 (nwt M c K x) i
    rw [e1, mv_congr M (nwt_pe_comm M h c K x) i, nwt_pe_comm M h c K x i]

theorem pw_eigen {n : Nat} (M : Fin n → Fin n → F) {w : Fin n → F} {a : F}
    (hw : ∀ i, mv M w i = a * w i) : ∀ (k : Nat) (i : Fin n), pw M k w i = fpw a k * w i
  | 0, i => (CRing.one_mul (w i)).symm
  | k+1, i => by
    show mv M (pw M k w) i = a * fpw a k * w i
    rw [mv_congr M (pw_eigen M hw k) i, mv_smul, hw i]
    ring

theorem pe_eigen {n d : Nat} (M : Fin n → Fin n → F) (h : Fin d → F) {w : Fin n → F} {a : F}
    (hw : ∀ i, mv M w i = a * w i) (i : Fin n) : pe M h w i = peval h a * w i := by
  show pw M d w i + ∑ l, h l * pw M l.val w i = (fpw a d + ∑ l, h l * fpw a l.val) * w i
  rw [pw_eigen M hw d i, sum_congr (fun l => by rw [pw_eigen M hw l.val i]), CRing.add_mul,
    ← sum_mul_right]
  exact congrArg (HAdd.hAdd _) (sum_congr (fun l => (CRing.mul_assoc _ _ _).symm))

def KryM {n r : Nat} (M : Fin n → Fin n → F) (z : Fin r → Fin n → F) (J : Fin r → Bool) (K : Nat)
    (y : Fin n → F) : Prop :=
  ∃ c : Fin r → Fin K → F, (∀ t, J t = false → ∀ k, c t k = 0) ∧
    ∀ i, y i = ∑ t, ∑ k, c t k * pw M k.val (z t) i

theorem kry_congr {n r K : Nat} {M : Fin n → Fin n → F} {z : Fin r → Fin n → F} {J : Fin r → Bool}
    {y y' : Fin n → F} (h : ∀ i, y i = y' i) (hy : KryM M z J K y) : KryM M z J K y' := by
  obtain ⟨c, hc0, hc⟩ := hy
  exact ⟨c, hc0, fun i => (h i).symm.trans (hc i)⟩

theorem kry_lc {n r K q : Nat} {M : Fin n → Fin n → F} {z : Fin r → Fin n → F} {J : Fin r → Bool}
    (d : Fin q → F) {b : Fin q → Fin n → F} (hb : ∀ l, KryM M z J K (b l)) : KryM M z J K (lc d b) := by
  obtain ⟨C, hC⟩ := fin_choice hb
  refine ⟨fun t k => ∑ l, d l * C l t k, fun t ht k => ?_, fun i => ?_⟩
  · exact sum_eq_zero (fun l => by rw [(hC l).1 t ht k, rmul_zero])
  · show ∑ l, d l * b l i = ∑ t, ∑ k, (∑ l, d l * C l t k) * pw M k.val (z t) i
    have e1 : ∀ l, d l * b l i = ∑ t, ∑ k, d l * (C l t k * pw M k.val (z t) i) := by
      intro l
      rw [(hC l).2 i, ← sum_mul_left]
      exact sum_congr (fun t => (sum_mul_left _ _).symm)
    rw [sum_congr e1]
    refine (sum_comm (fun l t => ∑ k, d l * (C l t k * pw M k.val (z t) i))).trans
      (sum_congr (fun t => ?_))
    refine (sum_comm (fun l k => d l * (C l t k * pw M k.val (z t) i))).trans
      (sum_congr (fun k => ?_))
    rw [← sum_mul_right]
    exact sum_congr (fun l => (CRing.mul_assoc _ _ _).symm)

theorem kry_lc2 {n r K r' K' : Nat} {M : Fin n → Fin n → F} {z : Fin r → Fin n → F} {J : Fin r → Bool}
    (c : Fin r' → Fin K' → F) {b : Fin r' → Fin K' → Fin n → F} (hb : ∀ t k, KryM M z J K (b t k)) :
    KryM M z J K (fun i => ∑ t, ∑ k, c t k * b t k i) := by
  have h := kry_lc (fun _ => (1 : F)) (fun t => kry_lc (c t) (hb t))
  exact kry_congr (fun _ => sum_congr (fun _ => CRing.one_mul _)) h

theorem kry_zero {n r K : Nat} (M : Fin n → Fin n → F) (z : Fin r → Fin n → F) (J : Fin r → Bool) :
    KryM M z J K (fun _ => 0) :=
  ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ => (sum_eq_zero (fun _ => sum_eq_zero (fun _ => rzero_mul _))).symm⟩

theorem kry_add {n r K : Nat} {M : Fin n → Fin n → F} {z : Fin r → Fin n → F} {J : Fin r → Bool}
    {x y : Fin n → F} (hx : KryM M z J K x) (hy : KryM M z J K y) : KryM M z J K (fun i => x i + y i) := by
  obtain ⟨c, hc0, hc⟩ := hx
  obtain ⟨c', hc0', hc'⟩ := hy
  refine ⟨fun t k => c t k + c' t k, fun t ht k => ?_, fun i => ?_⟩
  · show c t k + c' t k = 0
    rw [hc0 t ht k, hc0' t ht k, CRing.zero_add]
  · show x i + y i = ∑ t, ∑ k, (c t k + c' t k) * pw M k.val (z t) i
    rw [hc i, hc' i, ← sum_add]
    refine sum_congr (fun t => ?_)
    rw [← sum_add]
    exact sum_congr (fun k => (CRing.add_mul _ _ _).symm)

theorem kry_smul {n r K : Nat} {M : Fin n → Fin n → F} {z : Fin r → Fin n → F} {J : Fin r → Bool}
    (a : F) {x : Fin n → F} (hx : KryM M z J K x) : KryM M z J K (fun i => a * x i) := by
  obtain ⟨c, hc0, hc⟩ := hx
  refine ⟨fun t k => a * c t k, fun t ht k => ?_, fun i => ?_⟩
  · show a * c t k = 0
    rw [hc0 t ht k, rmul_zero]
  · show a * x i = ∑ t, ∑ k, (a * c t k) * pw M k.val (z t) i
    rw [hc i, ← sum_mul_left]
    refine sum_congr (fun t => ?_)
    rw [← sum_mul_left]
    exact sum_congr (fun k => (CRing.mul_assoc _ _ _).symm)

theorem kry_sub {n r K : Nat} {M : Fin n → Fin n → F} {z : Fin r → Fin n → F} {J : Fin r → Bool}
    {x y : Fin n → F} (hx : KryM M z J K x) (hy : KryM M z J K y) : KryM M z J K (fun i => x i - y i) :=
  kry_congr (fun i => by show x i + (-1) * y i = x i - y i; ring) (kry_add hx (kry_smul (-1) hy))

theorem kry_gen {n r K : Nat} (M : Fin n → Fin n → F) (z : Fin r → Fin n → F) (J : Fin r → Bool)
    {t : Fin r} (ht : J t = true) {k : Nat} (hk : k < K) : KryM M z J K (pw M k (z t)) := by
  refine ⟨fun t' k' => if t' = t then (if k'.val = k then 1 else 0) else 0, fun t' ht' k' => ?_, fun i => ?_⟩
  · have hne : t' ≠ t := fun e => by rw [e, ht] at ht'; exact Bool.noConfusion ht'
    show (if t' = t then (if k'.val = k then (1 : F) else 0) else 0) = 0
    exact ite_eq_right hne
  · show pw M k (z t) i
      = ∑ t', ∑ k', (if t' = t then (if k'.val = k then (1 : F) else 0) else 0) * pw M k'.val (z t') i
    refine Eq.symm ((sum_single t _ (fun t' ht' => ?_)).trans ?_)
    · exact sum_eq_zero (fun k' => by rw [ite_eq_right ht', rzero_mul])
    · refine (sum_single ⟨k, hk⟩ _ (fun k' hk' => ?_)).trans ?_
      · have hv : k'.val ≠ k := fun e => hk' (Fin.ext e)
        rw [ite_eq_left rfl, ite_eq_right hv, rzero_mul]
      · show (if t = t then (if k = k then (1 : F) else 0) else 0) * pw M k (z t) i = pw M k (z t) i
        rw [ite_eq_left rfl, ite_eq_left rfl, CRing.one_mul]

theorem kry_of_span {n r K : Nat} (M : Fin n → Fin n → F) (z : Fin r → Fin n → F) (J : Fin r → Bool)
    {y : Fin n → F} (hy : InSpanM z J y) : KryM M z J (K+1) y := by
  obtain ⟨c, hc0, hc⟩ := hy
  refine ⟨fun t => fcons (c t) (fun _ => 0), fun t ht k => ?_, fun i => ?_⟩
  · cases fin_cases0 k with
    | inl e => rw [e]; exact hc0 t ht
    | inr e => obtain ⟨k', e⟩ := e; rw [e]; rfl
  · rw [hc i]
    refine sum_congr (fun t => ?_)
    show c t * z t i = fcons (c t) (fun _ => (0 : F)) fz * pw M 0 (z t) i
      + sum (fun k : Fin K => fcons (c t) (fun _ => (0 : F)) k.succ * pw M k.succ.val (z t) i)
    show c t * z t i = c t * z t i + sum (fun k : Fin K => (0 : F) * pw M k.succ.val (z t) i)
    rw [sum_eq_zero (fun k => rzero_mul _), radd_zero]

theorem kry_shift {n r K : Nat} {M : Fin n → Fin n → F} {z : Fin r → Fin n → F} {J : Fin r → Bool}
    {y : Fin n → F} (hy : KryM M z J K y) : KryM M z J (K+1) (mv M y) := by
  obtain ⟨c, hc0, hc⟩ := hy
  refine ⟨fun t => fcons 0 (c t), fun t ht k => ?_, fun i => ?_⟩
  · cases fin_cases0 k with
    | inl e => rw [e]; rfl
    | inr e => obtain ⟨k', e⟩ := e; rw [e]; exact hc0 t ht k'
  · rw [mv_congr M hc i]
    have e1 : mv M (fun j => ∑ t, ∑ k, c t k * pw M k.val (z t) j) i
        = ∑ t, ∑ k, c t k * pw M (k.val + 1) (z t) i := by
      show ∑ j, M i j * ∑ t, ∑ k, c t k * pw M k.val (z t) j = _
      have e2 : ∀ j, M i j * ∑ t, ∑ k, c t k * pw M k.val (z t) j
          = ∑ t, ∑ k, c t k * (M i j * pw M k.val (z t) j) := by
        intro j
        rw [← sum_mul_left]
        exact sum_congr (fun t => by rw [← sum_mul_left]; exact sum_congr (fun k => rmul_left_comm _ _ _))
      rw [sum_congr e2, sum_comm]
      refine sum_congr (fun t => ?_)
      rw [sum_comm]
      exact sum_congr (fun k => sum_mul_left _ _)
    rw [e1]
    refine sum_congr (fun t => ?_)
    show _ = (0 : F) * pw M 0 (z t) i + sum (fun k : Fin K => c t k * pw M (k.val + 1) (z t) i)
    rw [rzero_mul, CRing.zero_add]

theorem kry_succ {n r K : Nat} {M : Fin n → Fin n → F} {z : Fin r → Fin n → F} {J : Fin r → Bool}
    {y : Fin n → F} (hy : KryM M z J K y) : KryM M z J (K+1) y := by
  obtain ⟨c, hc0, hc⟩ := hy
  refine ⟨fun t k => if h : k.val < K then c t ⟨k.val, h⟩ else 0, fun t ht k => ?_, fun i => ?_⟩
  · show (if h : k.val < K then c t ⟨k.val, h⟩ else 0) = 0
    cases Nat.lt_or_ge k.val K with
    | inl h => rw [dite_eq_left h]; exact hc0 t ht _
    | inr h => exact dite_eq_right (fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le e h))
  · rw [hc i]
    refine sum_congr (fun t => ?_)
    rw [sum_last (fun k : Fin (K+1) => (if h : k.val < K then c t ⟨k.val, h⟩ else 0) * pw M k.val (z t) i)]
    have e1 : (if h : (Fin.last K).val < K then c t ⟨(Fin.last K).val, h⟩ else 0) = 0 :=
      dite_eq_right (fun e => Nat.lt_irrefl _ e)
    rw [e1, rzero_mul, radd_zero]
    refine sum_congr (fun k => ?_)
    show c t k * pw M k.val (z t) i
      = (if h : k.val < K then c t ⟨k.val, h⟩ else 0) * pw M k.val (z t) i
    rw [dite_eq_left k.isLt]

theorem kry_mono {n r K K' : Nat} {M : Fin n → Fin n → F} {z : Fin r → Fin n → F} {J : Fin r → Bool}
    {y : Fin n → F} (hy : KryM M z J K y) (hK : K ≤ K') : KryM M z J K' y := by
  obtain ⟨d, rfl⟩ := Nat.le.dest hK
  clear hK
  induction d with
  | zero => exact hy
  | succ d ih => exact kry_succ ih

theorem kry_off {n r K : Nat} {M : Fin n → Fin n → F} {z : Fin r → Fin n → F} {J : Fin r → Bool}
    (hJ : ∀ t, J t = false) {y : Fin n → F} (hy : KryM M z J K y) (i : Fin n) : y i = 0 := by
  obtain ⟨c, hc0, hc⟩ := hy
  rw [hc i]
  exact sum_eq_zero (fun t => sum_eq_zero (fun k => by rw [hc0 t (hJ t) k, rzero_mul]))

theorem kry_span {n r : Nat} (M : Fin n → Fin n → F) (z : Fin r → Fin n → F) (J : Fin r → Bool) :
    ∀ K : Nat, SpanBy (KryM M z J K) (K * cnt J)
  | 0 => by
    show SpanBy (KryM M z J 0) (0 * cnt J)
    rw [Nat.zero_mul]
    refine ⟨fun t => t.elim0, fun x hx => ⟨fun t => t.elim0, fun i => ?_⟩⟩
    obtain ⟨c, _, hc⟩ := hx
    rw [hc i]
    exact sum_eq_zero (fun t => rfl)
  | K+1 => by
    have h := spanBy_add (kry_span M z J K) (spanBy_mask (fun t => pw M K (z t)) J)
    rw [Nat.succ_mul]
    refine spanBy_sub (fun x hx => ?_) h
    obtain ⟨c, hc0, hc⟩ := hx
    refine ⟨fun i => ∑ t, sum (fun k : Fin K => c t (Fin.castSucc k) * pw M k.val (z t) i),
      fun i => lc (fun t => c t (Fin.last K)) (fun t => pw M K (z t)) i,
      ⟨fun t k => c t (Fin.castSucc k), fun t ht k => hc0 t ht _, fun _ => rfl⟩,
      ⟨fun t => c t (Fin.last K), fun t ht => hc0 t ht _, fun _ => rfl⟩, fun i => ?_⟩
    rw [hc i]
    show ∑ t, ∑ k, c t k * pw M k.val (z t) i
      = (∑ t, sum (fun k : Fin K => c t (Fin.castSucc k) * pw M k.val (z t) i))
        + ∑ t, c t (Fin.last K) * pw M K (z t) i
    rw [← sum_add]
    refine sum_congr (fun t => ?_)
    exact sum_last (fun k : Fin (K+1) => c t k * pw M k.val (z t) i)

theorem kry_div_gen {n r d K : Nat} (M : Fin n → Fin n → F) (z : Fin r → Fin n → F) (J : Fin r → Bool)
    (h : Fin d → F) {t : Fin r} (ht : J t = true) :
    ∀ k, k < K → ∃ w x, KryM M z J d w ∧ KryM M z J K x ∧ ∀ i, pw M k (z t) i = w i + pe M h x i := by
  intro k
  induction k using nat_strong with
  | h k ih =>
    intro hk
    cases Nat.lt_or_ge k d with
    | inl hkd =>
      exact ⟨pw M k (z t), fun _ => 0, kry_gen M z J ht hkd, kry_zero M z J,
        fun i => by rw [isLin_zero (isLin_pe M h) i, radd_zero]⟩
    | inr hkd =>
      obtain ⟨k', hk'⟩ := Nat.le.dest hkd

      have hk'K : k' < K := by
        have : k' ≤ k := by rw [← hk']; exact Nat.le_add_left _ _
        exact Nat.lt_of_le_of_lt this hk
      have hl : ∀ l : Fin d, k' + l.val < k := by
        intro l
        have := l.isLt
        rw [← hk']
        lin [k', l.val, d] using this
      obtain ⟨W, hW0⟩ := fin_choice (fun l : Fin d => ih (k' + l.val) (hl l)
        (Nat.lt_trans (hl l) hk))
      obtain ⟨X, hW⟩ := fin_choice hW0
      refine ⟨fun i => -(lc h W i), fun i => pw M k' (z t) i - lc h X i, ?_, ?_, fun i => ?_⟩
      · exact kry_congr (fun i => by show (-1) * lc h W i = -(lc h W i); ring)
          (kry_smul (-1) (kry_lc h (fun l => (hW l).1)))
      · exact kry_sub (kry_gen M z J ht hk'K) (kry_lc h (fun l => (hW l).2.1))
      ·
        have e1 : pe M h (fun j => pw M k' (z t) j - lc h X j) i
            = pe M h (pw M k' (z t)) i - lc h (fun l => pe M h (X l)) i := by
          rw [isLin_sub' (isLin_pe M h) (pw M k' (z t)) (lc h X) i, (isLin_pe M h).lin]
          rfl
        rw [e1]

        have e4 : pe M h (pw M k' (z t)) i = pw M k (z t) i + ∑ l, h l * (W l i + pe M h (X l) i) := by
          show pw M d (pw M k' (z t)) i + ∑ l, h l * pw M l.val (pw M k' (z t)) i = _
          rw [← pw_add M k' d (z t) i, Nat.add_comm k' d, hk']
          exact congrArg (HAdd.hAdd _) (sum_congr (fun l => by
            rw [← pw_add M k' l.val (z t) i, (hW l).2.2 i]))
        rw [e4]
        show _ = -(∑ l, h l * W l i) + (pw M k (z t) i + ∑ l, h l * (W l i + pe M h (X l) i)
          - ∑ l, h l * pe M h (X l) i)
        have e5 : ∑ l, h l * (W l i + pe M h (X l) i) = ∑ l, h l * W l i + ∑ l, h l * pe M h (X l) i := by
          rw [← sum_add]; exact sum_congr (fun l => rmul_add _ _ _)
        rw [e5]
        ring

theorem kry_div {n r d K : Nat} (M : Fin n → Fin n → F) (z : Fin r → Fin n → F) (J : Fin r → Bool)
    (h : Fin d → F) {y : Fin n → F} (hy : KryM M z J K y) :
    ∃ w x, KryM M z J d w ∧ KryM M z J K x ∧ ∀ i, y i = w i + pe M h x i := by
  obtain ⟨c, hc0, hc⟩ := hy
  have hg : ∀ t (k : Fin K), ∃ w x, KryM M z J d w ∧ KryM M z J K x ∧
      ∀ i, c t k * pw M k.val (z t) i = c t k * (w i + pe M h x i) := by
    intro t k
    cases e : J t with
    | false =>
      exact ⟨fun _ => 0, fun _ => 0, kry_zero M z J, kry_zero M z J, fun i => by rw [hc0 t e k, rzero_mul, rzero_mul]⟩
    | true =>
      obtain ⟨w, x, hw, hx, he⟩ := kry_div_gen M z J h e k.val k.isLt
      exact ⟨w, x, hw, hx, fun i => by rw [he i]⟩
  have hg2 : ∀ t, ∃ Wt : Fin K → Fin n → F, ∃ Xt : Fin K → Fin n → F, ∀ k,
      KryM M z J d (Wt k) ∧ KryM M z J K (Xt k) ∧
        ∀ i, c t k * pw M k.val (z t) i = c t k * (Wt k i + pe M h (Xt k) i) := by
    intro t
    obtain ⟨Wt, hWt⟩ := fin_choice (hg t)
    obtain ⟨Xt, hXt⟩ := fin_choice hWt
    exact ⟨Wt, Xt, hXt⟩
  obtain ⟨W, hW⟩ := fin_choice hg2
  obtain ⟨X, hX⟩ := fin_choice hW
  refine ⟨fun i => ∑ t, ∑ k, c t k * W t k i, fun i => ∑ t, ∑ k, c t k * X t k i,
    kry_lc2 c (fun t k => (hX t k).1), kry_lc2 c (fun t k => (hX t k).2.1), fun i => ?_⟩
  rw [hc i, isLin_lc2 (isLin_pe M h) c X i, ← sum_add]
  refine sum_congr (fun t => ?_)
  rw [← sum_add]
  refine sum_congr (fun k => ?_)
  rw [(hX t k).2.2 i, rmul_add]

end

end LocalAlgebraRank.PencilKit
