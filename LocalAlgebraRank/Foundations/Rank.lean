import LocalAlgebraRank.Foundations.LinAlg

/-!
# `LocalAlgebraRank.Foundations.Rank`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.Foundations

section
variable {F : Type} [Add F] [Mul F] [∀ n, OfNat F n]

def Decomp {n m p r : Nat} (f : (Fin n → F) → (Fin m → F) → Fin p → F)
    (u : Fin r → Fin n → F) (v : Fin r → Fin m → F) (w : Fin r → Fin p → F) : Prop :=
  ∀ x y k, f x y k = ∑ t, dot (u t) x * dot (v t) y * w t k

def BilinRankLE {n m p : Nat} (f : (Fin n → F) → (Fin m → F) → Fin p → F) (r : Nat) : Prop :=
  ∃ (u : Fin r → Fin n → F) (v : Fin r → Fin m → F) (w : Fin r → Fin p → F), Decomp f u v w

def bil {n m p : Nat} (T : Fin n → Fin m → Fin p → F) (x : Fin n → F) (y : Fin m → F) : Fin p → F :=
  fun k => ∑ i, ∑ j, x i * y j * T i j k

def codeword {r n : Nat} (u : Fin r → Fin n → F) (x : Fin n → F) : Fin r → F := fun t => dot (u t) x

def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n+1, p => p fz && allFin n (fun i => p i.succ)

theorem allFin_sound : ∀ {n : Nat} {p : Fin n → Bool}, allFin n p = true → ∀ i, p i = true
  | 0, _, _, i => i.elim0
  | n+1, p, h, i => by
    have h' : (p fz && allFin n (fun i => p i.succ)) = true := h
    cases e : p fz with
    | false =>
      rw [e] at h'
      have h0 : false = true := h'
      exact Bool.noConfusion h0
    | true =>
      rw [e] at h'
      have h2 : allFin n (fun i => p i.succ) = true := h'
      cases fin_cases0 i with
      | inl ei => rw [ei]; exact e
      | inr ei => obtain ⟨j, rfl⟩ := ei; exact allFin_sound h2 j

theorem decomp_ext {n m p r : Nat} {f : (Fin n → F) → (Fin m → F) → Fin p → F}
    {u : Fin r → Fin n → F} {v : Fin r → Fin m → F} {w : Fin r → Fin p → F} (h : Decomp f u v w)
    {x x' : Fin n → F} {y y' : Fin m → F} (hx : ∀ i, x i = x' i) (hy : ∀ j, y j = y' j) (k : Fin p) :
    f x y k = f x' y' k := by
  rw [h, h]
  exact sum_congr (fun t => by rw [dot_congr (fun _ => rfl) hx, dot_congr (fun _ => rfl) hy])

theorem rank_ext {n m p r : Nat} {f : (Fin n → F) → (Fin m → F) → Fin p → F} (h : BilinRankLE f r)
    {x x' : Fin n → F} {y y' : Fin m → F} (hx : ∀ i, x i = x' i) (hy : ∀ j, y j = y' j) (k : Fin p) :
    f x y k = f x' y' k := by
  obtain ⟨u, v, w, hd⟩ := h
  exact decomp_ext hd hx hy k

theorem rank_congr {n m p r : Nat} {f g : (Fin n → F) → (Fin m → F) → Fin p → F}
    (h : ∀ x y k, f x y k = g x y k) (hf : BilinRankLE f r) : BilinRankLE g r := by
  obtain ⟨u, v, w, hd⟩ := hf
  exact ⟨u, v, w, fun x y k => (h x y k).symm.trans (hd x y k)⟩

theorem bil_ext {n m p : Nat} (T : Fin n → Fin m → Fin p → F) {x x' : Fin n → F} {y y' : Fin m → F}
    (hx : ∀ i, x i = x' i) (hy : ∀ j, y j = y' j) (k : Fin p) : bil T x y k = bil T x' y' k :=
  sum_congr (fun i => sum_congr (fun j => by rw [hx i, hy j]))

end

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [CRing F]

theorem rank_succ {n m p r : Nat} {f : (Fin n → F) → (Fin m → F) → Fin p → F}
    (hf : BilinRankLE f r) : BilinRankLE f (r+1) := by
  obtain ⟨u, v, w, hd⟩ := hf
  refine ⟨fcons (fun _ => 0) u, fcons (fun _ => 0) v, fcons (fun _ => 0) w, fun x y k => ?_⟩
  rw [sum_succ, hd x y k]
  show _ = dot (fun _ => 0) x * dot (fun _ => 0) y * (0 : F) + _
  rw [rmul_zero, CRing.zero_add]
  rfl

theorem rank_mono {n m p r s : Nat} {f : (Fin n → F) → (Fin m → F) → Fin p → F}
    (hf : BilinRankLE f r) (h : r ≤ s) : BilinRankLE f s := by
  obtain ⟨d, rfl⟩ := Nat.le.dest h
  clear h
  induction d with
  | zero => exact hf
  | succ d ih => exact rank_succ ih

theorem rank_left {n n' m p r : Nat} {f : (Fin n → F) → (Fin m → F) → Fin p → F}
    (A : Fin n → Fin n' → F) (hf : BilinRankLE f r) : BilinRankLE (fun z y => f (mv A z) y) r := by
  obtain ⟨u, v, w, hd⟩ := hf
  exact ⟨fun t => mvT A (u t), v, w, fun z y k => by
    show f (mv A z) y k = _
    rw [hd]; exact sum_congr (fun t => by rw [dot_mv])⟩

theorem rank_right {n m m' p r : Nat} {f : (Fin n → F) → (Fin m → F) → Fin p → F}
    (B : Fin m → Fin m' → F) (hf : BilinRankLE f r) : BilinRankLE (fun x z => f x (mv B z)) r := by
  obtain ⟨u, v, w, hd⟩ := hf
  exact ⟨u, fun t => mvT B (v t), w, fun x z k => by
    show f x (mv B z) k = _
    rw [hd]; exact sum_congr (fun t => by rw [dot_mv])⟩

theorem rank_out {n m p p' r : Nat} {f : (Fin n → F) → (Fin m → F) → Fin p → F}
    (Q : Fin p' → Fin p → F) (hf : BilinRankLE f r) : BilinRankLE (fun x y => mv Q (f x y)) r := by
  obtain ⟨u, v, w, hd⟩ := hf
  refine ⟨u, v, fun t => mv Q (w t), fun x y k => ?_⟩
  show dot (Q k) (f x y) = _
  rw [dot_congr (fun _ => rfl) (fun q => hd x y q), dot_lin]
  rfl

theorem drop_term {n m p r : Nat} {f : (Fin n → F) → (Fin m → F) → Fin p → F}
    {u : Fin (r+1) → Fin n → F} {v : Fin (r+1) → Fin m → F} {w : Fin (r+1) → Fin p → F}
    (hd : Decomp f u v w) (t0 : Fin (r+1)) (h0 : ∀ x, dot (u t0) x = 0) : BilinRankLE f r := by
  refine ⟨fun j => u (skip t0 j), fun j => v (skip t0 j), fun j => w (skip t0 j), fun x y k => ?_⟩
  rw [hd, sum_skip t0, h0 x, rzero_mul, rzero_mul, CRing.zero_add]

theorem drop_term_right {n m p r : Nat} {f : (Fin n → F) → (Fin m → F) → Fin p → F}
    {u : Fin (r+1) → Fin n → F} {v : Fin (r+1) → Fin m → F} {w : Fin (r+1) → Fin p → F}
    (hd : Decomp f u v w) (t0 : Fin (r+1)) (h0 : ∀ y, dot (v t0) y = 0) : BilinRankLE f r := by
  refine ⟨fun j => u (skip t0 j), fun j => v (skip t0 j), fun j => w (skip t0 j), fun x y k => ?_⟩
  rw [hd, sum_skip t0, h0 y, rmul_zero, rzero_mul, CRing.zero_add]

theorem sum_comm3 {a b c : Nat} (f : Fin a → Fin b → Fin c → F) :
    ∑ i, ∑ j, ∑ t, f i j t = ∑ t, ∑ i, ∑ j, f i j t := by
  rw [sum_congr (fun i => sum_comm (fun j t => f i j t))]
  exact sum_comm (fun i t => ∑ j, f i j t)

theorem bil_decomp {n m p r : Nat} {T : Fin n → Fin m → Fin p → F}
    {u : Fin r → Fin n → F} {v : Fin r → Fin m → F} {w : Fin r → Fin p → F}
    (h : ∀ i j k, T i j k = ∑ t, u t i * v t j * w t k) : Decomp (bil T) u v w := by
  intro x y k
  show ∑ i, ∑ j, x i * y j * T i j k = _
  have e1 : ∀ i j, x i * y j * T i j k = ∑ t, (u t i * x i) * (v t j * y j) * w t k := by
    intro i j; rw [h i j k, ← sum_mul_left]; exact sum_congr (fun t => by ring)
  rw [sum_congr (fun i => sum_congr (fun j => e1 i j)), sum_comm3]
  refine sum_congr (fun t => ?_)
  show _ = (∑ i, u t i * x i) * (∑ j, v t j * y j) * w t k
  rw [CRing.mul_assoc, ← sum_mul_right]
  refine sum_congr (fun i => ?_)
  rw [← sum_mul_right, ← sum_mul_left]
  exact sum_congr (fun j => by ring)

theorem bil_ev {n m p : Nat} (T : Fin n → Fin m → Fin p → F) (i : Fin n) (j : Fin m) (k : Fin p) :
    bil T (ev i) (ev j) k = T i j k := by
  show ∑ i', ∑ j', ev i i' * ev j j' * T i' j' k = T i j k
  have h1 : ∀ i', ∑ j', ev i i' * ev j j' * T i' j' k = ev i i' * T i' j k := by
    intro i'
    have h2 : ∀ j', ev i i' * ev j j' * T i' j' k = ev i i' * (ev j j' * T i' j' k) :=
      fun j' => CRing.mul_assoc _ _ _
    rw [sum_congr h2, sum_mul_left]
    have e : (∑ j', ev j j' * T i' j' k) = T i' j k := dot_ev_left (fun j' => T i' j' k) j
    rw [e]
  rw [sum_congr h1]
  exact dot_ev_left (fun i' => T i' j k) i

theorem bil_lin_left {n m p q : Nat} (T : Fin n → Fin m → Fin p → F) (c : Fin q → F)
    (a : Fin q → Fin n → F) (y : Fin m → F) (k : Fin p) :
    bil T (fun i => ∑ l, c l * a l i) y k = ∑ l, c l * bil T (a l) y k := by
  show ∑ i, ∑ j, (∑ l, c l * a l i) * y j * T i j k = ∑ l, c l * ∑ i, ∑ j, a l i * y j * T i j k
  have h1 : ∀ i j, (∑ l, c l * a l i) * y j * T i j k = ∑ l, c l * (a l i * y j * T i j k) := by
    intro i j
    rw [CRing.mul_assoc, ← sum_mul_right]
    exact sum_congr (fun l => by ring)
  rw [sum_congr (fun i => sum_congr (fun j => h1 i j))]
  rw [sum_congr (fun i => sum_comm (fun j l => c l * (a l i * y j * T i j k)))]
  rw [sum_comm]
  exact sum_congr (fun l => by
    rw [← sum_mul_left]
    exact sum_congr (fun i => sum_mul_left _ _))

theorem bil_lin_right {n m p q : Nat} (T : Fin n → Fin m → Fin p → F) (c : Fin q → F)
    (x : Fin n → F) (b : Fin q → Fin m → F) (k : Fin p) :
    bil T x (fun j => ∑ l, c l * b l j) k = ∑ l, c l * bil T x (b l) k := by
  show ∑ i, ∑ j, x i * (∑ l, c l * b l j) * T i j k = ∑ l, c l * ∑ i, ∑ j, x i * b l j * T i j k
  have h1 : ∀ i j, x i * (∑ l, c l * b l j) * T i j k = ∑ l, c l * (x i * b l j * T i j k) := by
    intro i j
    rw [CRing.mul_comm (x i), CRing.mul_assoc, ← sum_mul_right]
    exact sum_congr (fun l => by ring)
  rw [sum_congr (fun i => sum_congr (fun j => h1 i j))]
  rw [sum_congr (fun i => sum_comm (fun j l => c l * (x i * b l j * T i j k)))]
  rw [sum_comm]
  exact sum_congr (fun l => by
    rw [← sum_mul_left]
    exact sum_congr (fun i => sum_mul_left _ _))

end

section
variable {F : Type} [FieldOps F]

def wt {r : Nat} (c : Fin r → F) : Nat := cnt (fun t => !FieldOps.isZ (c t))

theorem wt_le {r : Nat} (c : Fin r → F) : wt c ≤ r := cnt_le _

end

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [FieldOps F] [Fld F]

def feq (a b : F) : Bool := FieldOps.isZ (a - b)

theorem feq_sound {a b : F} (h : feq a b = true) : a = b := req_of_sub_zero (Fld.isZ_true _ h)

def tcheck {n m p r : Nat} (T : Fin n → Fin m → Fin p → F)
    (u : Fin r → Fin n → F) (v : Fin r → Fin m → F) (w : Fin r → Fin p → F) : Bool :=
  allFin n (fun i => allFin m (fun j => allFin p (fun k => feq (T i j k) (∑ t, u t i * v t j * w t k))))

theorem tcheck_sound {n m p r : Nat} {T : Fin n → Fin m → Fin p → F}
    {u : Fin r → Fin n → F} {v : Fin r → Fin m → F} {w : Fin r → Fin p → F}
    (h : tcheck T u v w = true) (i : Fin n) (j : Fin m) (k : Fin p) :
    T i j k = ∑ t, u t i * v t j * w t k :=
  feq_sound (allFin_sound (allFin_sound (allFin_sound h i) j) k)

theorem decomp_of_check {n m p r : Nat} {f : (Fin n → F) → (Fin m → F) → Fin p → F}
    {T : Fin n → Fin m → Fin p → F} (hf : ∀ x y k, f x y k = bil T x y k)
    {u : Fin r → Fin n → F} {v : Fin r → Fin m → F} {w : Fin r → Fin p → F}
    (h : tcheck T u v w = true) : Decomp f u v w := fun x y k =>
  (hf x y k).trans (bil_decomp (tcheck_sound h) x y k)

theorem subst_left {n m p r : Nat} {f : (Fin (n+1) → F) → (Fin m → F) → Fin p → F}
    {u : Fin (r+1) → Fin (n+1) → F} {v : Fin (r+1) → Fin m → F} {w : Fin (r+1) → Fin p → F}
    (hd : Decomp f u v w) (t0 : Fin (r+1)) (c : Fin (n+1)) (hc : u t0 c ≠ 0) :
    BilinRankLE (fun z y => f (mv (kerP (u t0) c) z) y) r := by
  have hd' : Decomp (fun z y => f (mv (kerP (u t0) c) z) y) (fun t => mvT (kerP (u t0) c) (u t)) v w :=
    fun z y k => by
      show f (mv (kerP (u t0) c) z) y k = _
      rw [hd]; exact sum_congr (fun t => by rw [dot_mv])
  refine drop_term hd' t0 (fun z => ?_)
  rw [← dot_mv]; exact kerP_dot hc z

theorem subst_right {n m p r : Nat} {f : (Fin n → F) → (Fin (m+1) → F) → Fin p → F}
    {u : Fin (r+1) → Fin n → F} {v : Fin (r+1) → Fin (m+1) → F} {w : Fin (r+1) → Fin p → F}
    (hd : Decomp f u v w) (t0 : Fin (r+1)) (c : Fin (m+1)) (hc : v t0 c ≠ 0) :
    BilinRankLE (fun x z => f x (mv (kerP (v t0) c) z)) r := by
  have hd' : Decomp (fun x z => f x (mv (kerP (v t0) c) z)) u (fun t => mvT (kerP (v t0) c) (v t)) w :=
    fun x z k => by
      show f x (mv (kerP (v t0) c) z) k = _
      rw [hd]; exact sum_congr (fun t => by rw [dot_mv])
  refine drop_term_right hd' t0 (fun z => ?_)
  rw [← dot_mv]; exact kerP_dot hc z

theorem code_weight {n m p r q : Nat} {f : (Fin n → F) → (Fin m → F) → Fin p → F}
    {u : Fin r → Fin n → F} {v : Fin r → Fin m → F} {w : Fin r → Fin p → F}
    (hd : Decomp f u v w) (x : Fin n → F) (y : Fin q → Fin m → F)
    (hind : ∀ α : Fin q → F, (∀ k, ∑ l, α l * f x (y l) k = 0) → ∀ l, α l = 0) :
    q ≤ wt (codeword u x) := by
  refine inj_count (fun t l => dot (u t) x * dot (v t) (y l)) w _ ?_ ?_
  · intro t ht α k
    have h0 : dot (u t) x = 0 := by
      apply Fld.isZ_true
      cases e : FieldOps.isZ (dot (u t) x) with
      | true => rfl
      | false =>
        have : (!FieldOps.isZ (codeword u x t)) = false := ht
        rw [show codeword u x t = dot (u t) x from rfl, e] at this
        exact Bool.noConfusion this
    rw [dot_zero_of_left (fun l => by rw [h0, rzero_mul]), rzero_mul]
  · intro α hα
    apply hind
    intro k
    rw [← hα k]
    have h1 : ∀ l, α l * f x (y l) k = ∑ t, α l * (dot (u t) x * dot (v t) (y l)) * w t k := by
      intro l; rw [hd, ← sum_mul_left]; exact sum_congr (fun t => by ring)
    rw [sum_congr h1, sum_comm]
    refine sum_congr (fun t => ?_)
    rw [sum_mul_right, dot_comm (fun l => dot (u t) x * dot (v t) (y l)) α]
    rfl

theorem code_weight_inj {n m p r : Nat} {f : (Fin n → F) → (Fin m → F) → Fin p → F}
    {u : Fin r → Fin n → F} {v : Fin r → Fin m → F} {w : Fin r → Fin p → F}
    (hd : Decomp f u v w) (x : Fin n → F)
    (hinj : ∀ y, (∀ k, f x y k = 0) → ∀ j, y j = 0) : m ≤ wt (codeword u x) := by
  refine code_weight hd x ev (fun α hα => ?_)
  have h1 : ∀ k, f x α k = 0 := by
    intro k
    rw [← hα k, hd]
    have h2 : ∀ t, dot (u t) x * dot (v t) α * w t k
        = ∑ l, α l * (dot (u t) x * dot (v t) (ev l) * w t k) := by
      intro t
      have e : dot (v t) α = ∑ l, α l * dot (v t) (ev l) := by
        rw [← dot_lin]; exact dot_congr (fun _ => rfl) (fun i => ev_expand α i)
      rw [e, ← sum_mul_left, ← sum_mul_right]
      exact sum_congr (fun l => by ring)
    rw [sum_congr h2, sum_comm]
    refine sum_congr (fun l => ?_)
    rw [sum_mul_left, ← hd]
  exact hinj α h1

theorem rank_ge_of_inj {n m p r : Nat} {f : (Fin n → F) → (Fin m → F) → Fin p → F}
    (hf : BilinRankLE f r) (x : Fin n → F)
    (hinj : ∀ y, (∀ k, f x y k = 0) → ∀ j, y j = 0) : m ≤ r := by
  obtain ⟨u, v, w, hd⟩ := hf
  exact Nat.le_trans (code_weight_inj hd x hinj) (wt_le _)

end

end LocalAlgebraRank.Foundations
