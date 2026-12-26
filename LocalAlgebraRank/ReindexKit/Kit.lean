import LocalAlgebraRank.MatrixKit.Idx

/-!
# `LocalAlgebraRank.ReindexKit.Kit`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.ReindexKit
open LocalAlgebraRank.Foundations

theorem sub_lt_of {i n n' : Nat} (h1 : i < n + n') (h2 : ¬ i < n) : i - n < n' := by
  have h3 : n ≤ i := (Nat.lt_or_ge i n).resolve_left h2
  have h4 : n + (i - n) = i := nadd_sub_of_le h3
  rw [← h4] at h1
  exact Nat.lt_of_add_lt_add_left h1

def fapp {α : Type} {n n' : Nat} (f : Fin n → α) (g : Fin n' → α) (i : Fin (n + n')) : α :=
  if h : i.val < n then f ⟨i.val, h⟩ else g ⟨i.val - n, sub_lt_of i.isLt h⟩

theorem fapp_left {α : Type} {n n' : Nat} (f : Fin n → α) (g : Fin n' → α) (i : Fin n) :
    fapp f g (Fin.castAdd n' i) = f i := by
  delta fapp
  exact dite_eq_left (show (Fin.castAdd n' i).val < n from i.isLt)

theorem fapp_right {α : Type} {n n' : Nat} (f : Fin n → α) (g : Fin n' → α) (j : Fin n') :
    fapp f g (Fin.natAdd n j) = g j := by
  have h : ¬ (Fin.natAdd n j).val < n :=
    fun h => Nat.lt_irrefl n (Nat.lt_of_le_of_lt (Nat.le_add_right n j.val) h)
  delta fapp
  rw [dite_eq_right h]
  exact congrArg g (Fin.ext (nadd_sub_cancel_left j.val n))

theorem fin_add_cases {a b : Nat} (K : Fin (a + b)) :
    (∃ i : Fin a, K = Fin.castAdd b i) ∨ (∃ j : Fin b, K = Fin.natAdd a j) := by
  by_cases h : K.val < a
  · exact Or.inl ⟨⟨K.val, h⟩, Fin.ext rfl⟩
  · have hle : a ≤ K.val := (Nat.lt_or_ge K.val a).resolve_left h
    exact Or.inr ⟨⟨K.val - a, sub_lt_of K.isLt h⟩, Fin.ext (nadd_sub_of_le hle).symm⟩

theorem rank_zero_of {R : Type} [Add R] [Mul R] [∀ n, OfNat R n] {n m p : Nat}
    {h : (Fin n → R) → (Fin m → R) → Fin p → R}
    (hh : ∀ x y k, h x y k = 0) : BilinRankLE h 0 :=
  ⟨fun t => t.elim0, fun t => t.elim0, fun t => t.elim0, fun x y k => hh x y k⟩

section
variable {R : Type} [Add R] [Mul R] [Neg R] [Sub R] [∀ n, OfNat R n] [CRing R]

theorem sum_last : ∀ {n : Nat} (f : Fin (n+1) → R),
    ∑ i, f i = (∑ i, f (Fin.castSucc i)) + f (Fin.last n)
  | 0, f => by
    show f fz + 0 = 0 + f (Fin.last 0)
    rw [radd_zero, CRing.zero_add]
    rfl
  | n+1, f => by
    have ih := sum_last (fun i => f (Fin.succ i))
    rw [sum_succ, ih, ← CRing.add_assoc]
    rfl

theorem sum_cn {a : Nat} : ∀ {b : Nat} (f : Fin (a + b) → R),
    ∑ i, f i = (∑ i, f (Fin.castAdd b i)) + ∑ j, f (Fin.natAdd a j)
  | 0, _ => (radd_zero _).symm
  | b+1, f => by
    have ih := sum_cn (fun i : Fin (a + b) => f (Fin.castSucc i))
    have hl := sum_last (fun j : Fin (b+1) => f (Fin.natAdd a j))
    refine (sum_last f).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => (∑ i, f (Fin.castAdd (b+1) i)) + z) hl.symm)
    refine (congrArg (fun z => z + f (Fin.last (a + b))) ih).trans ?_
    exact CRing.add_assoc _ _ _

theorem dot_fapp {a b : Nat} (u : Fin a → R) (u' : Fin b → R) (x : Fin (a + b) → R) :
    dot (fapp u u') x = dot u (fun i => x (Fin.castAdd b i)) + dot u' (fun j => x (Fin.natAdd a j)) := by
  show ∑ i, fapp u u' i * x i = (∑ i, u i * x (Fin.castAdd b i)) + ∑ j, u' j * x (Fin.natAdd a j)
  refine (sum_cn (fun i => fapp u u' i * x i)).trans ?_
  have e1 : ∀ i, fapp u u' (Fin.castAdd b i) * x (Fin.castAdd b i) = u i * x (Fin.castAdd b i) :=
    fun i => by rw [fapp_left]
  have e2 : ∀ j, fapp u u' (Fin.natAdd a j) * x (Fin.natAdd a j) = u' j * x (Fin.natAdd a j) :=
    fun j => by rw [fapp_right]
  rw [sum_congr e1, sum_congr e2]

theorem sum_assoc2 {a b : Nat} (c : Fin a → R) (m : Fin a → Fin b → R) (p : Fin b → R) :
    ∑ i, c i * ∑ j, m i j * p j = ∑ j, (∑ i, c i * m i j) * p j := by
  have e1 : ∀ i, c i * ∑ j, m i j * p j = ∑ j, c i * m i j * p j := fun i => by
    rw [← sum_mul_left]
    exact sum_congr (fun j => (CRing.mul_assoc _ _ _).symm)
  rw [sum_congr e1, sum_comm]
  exact sum_congr (fun j => sum_mul_right _ _)

theorem rank_add {n m p r s : Nat} {f g h : (Fin n → R) → (Fin m → R) → Fin p → R}
    (hf : BilinRankLE f r) (hg : BilinRankLE g s) (hh : ∀ x y k, h x y k = f x y k + g x y k) :
    BilinRankLE h (r + s) := by
  obtain ⟨u1, v1, w1, d1⟩ := hf
  obtain ⟨u2, v2, w2, d2⟩ := hg
  refine ⟨fapp u1 u2, fapp v1 v2, fapp w1 w2, fun x y k => ?_⟩
  have e1 : ∀ t : Fin r, dot (fapp u1 u2 (Fin.castAdd s t)) x * dot (fapp v1 v2 (Fin.castAdd s t)) y
      * fapp w1 w2 (Fin.castAdd s t) k = dot (u1 t) x * dot (v1 t) y * w1 t k :=
    fun t => by rw [fapp_left, fapp_left, fapp_left]
  have e2 : ∀ t : Fin s, dot (fapp u1 u2 (Fin.natAdd r t)) x * dot (fapp v1 v2 (Fin.natAdd r t)) y
      * fapp w1 w2 (Fin.natAdd r t) k = dot (u2 t) x * dot (v2 t) y * w2 t k :=
    fun t => by rw [fapp_right, fapp_right, fapp_right]
  rw [sum_cn, sum_congr e1, sum_congr e2, hh, d1, d2]

def nsum : {q : Nat} → (Fin q → Nat) → Nat
  | 0, _ => 0
  | _+1, c => c fz + nsum (fun o => c o.succ)

theorem rank_sum : ∀ {q n m p : Nat} (f : Fin q → (Fin n → R) → (Fin m → R) → Fin p → R)
    (c : Fin q → Nat), (∀ o, BilinRankLE (f o) (c o)) →
    ∀ {h : (Fin n → R) → (Fin m → R) → Fin p → R}, (∀ x y k, h x y k = ∑ o, f o x y k) →
    BilinRankLE h (nsum c)
  | 0, _, _, _, _, _, _, _, hh => rank_zero_of hh
  | _+1, _, _, _, f, c, hf, _, hh =>
    rank_add (g := fun x y k => ∑ o, f (Fin.succ o) x y k) (hf fz)
      (rank_sum (fun o => f o.succ) (fun o => c o.succ) (fun o => hf o.succ) (fun _ _ _ => rfl)) hh

theorem nsum_const : ∀ (q c : Nat), nsum (fun _ : Fin q => c) = q * c
  | 0, c => (Nat.zero_mul c).symm
  | q+1, c => by
    show c + nsum (fun _ : Fin q => c) = (q + 1) * c
    rw [nsum_const q c, Nat.succ_mul, Nat.add_comm]

theorem rank_smul {n m p r : Nat} {f h : (Fin n → R) → (Fin m → R) → Fin p → R} (c : R)
    (hf : BilinRankLE f r) (hh : ∀ x y k, h x y k = c * f x y k) : BilinRankLE h r := by
  obtain ⟨u, v, w, hd⟩ := hf
  refine ⟨u, v, fun t k => c * w t k, fun x y k => ?_⟩
  rw [hh, hd, ← sum_mul_left]
  exact sum_congr (fun t => by ring)

theorem rank_one_of {n m p : Nat} {h : (Fin n → R) → (Fin m → R) → Fin p → R}
    (a : Fin n → R) (b : Fin m → R) (c : Fin p → R)
    (hh : ∀ x y k, h x y k = dot a x * dot b y * c k) : BilinRankLE h 1 :=
  ⟨fun _ => a, fun _ => b, fun _ => c, fun x y k => by
    rw [hh]
    show _ = dot a x * dot b y * c k + 0
    rw [radd_zero]⟩

theorem tensor_of_decomp {n m p r : Nat} {T : Fin n → Fin m → Fin p → R}
    {u : Fin r → Fin n → R} {v : Fin r → Fin m → R} {w : Fin r → Fin p → R}
    (hd : Decomp (bil T) u v w) (i : Fin n) (j : Fin m) (k : Fin p) :
    T i j k = ∑ t, u t i * v t j * w t k := by
  rw [← bil_ev T i j k, hd]
  exact sum_congr (fun t => by rw [dot_ev, dot_ev])

def tens {n m p : Nat} (f : (Fin n → R) → (Fin m → R) → Fin p → R) : Fin n → Fin m → Fin p → R :=
  fun i j k => f (ev i) (ev j) k

theorem rank_bil_iff {n m p r : Nat} {f : (Fin n → R) → (Fin m → R) → Fin p → R} (hf : BilinRankLE f r) :
    BilinRankLE (bil (tens f)) r ∧ ∀ x y k, f x y k = bil (tens f) x y k := by
  obtain ⟨u, v, w, hd⟩ := hf
  have ht : ∀ i j k, tens f i j k = ∑ t, u t i * v t j * w t k := fun i j k => by
    show f (ev i) (ev j) k = _
    rw [hd]
    exact sum_congr (fun t => by rw [dot_ev, dot_ev])
  have hb : Decomp (bil (tens f)) u v w := bil_decomp ht
  exact ⟨⟨u, v, w, hb⟩, fun x y k => (hd x y k).trans (hb x y k).symm⟩

theorem rank_reindex {n m p n' m' p' r : Nat} {T : Fin n → Fin m → Fin p → R}
    {T' : Fin n' → Fin m' → Fin p' → R}
    (s1 : Fin n' → Fin n) (s2 : Fin m' → Fin m) (s3 : Fin p' → Fin p)
    (hT : ∀ i j k, T' i j k = T (s1 i) (s2 j) (s3 k)) (hf : BilinRankLE (bil T) r) :
    BilinRankLE (bil T') r := by
  obtain ⟨u, v, w, hd⟩ := hf
  exact ⟨fun t i => u t (s1 i), fun t j => v t (s2 j), fun t k => w t (s3 k), bil_decomp (fun i j k => by
    rw [hT]; exact tensor_of_decomp hd (s1 i) (s2 j) (s3 k))⟩

def swT {n m p : Nat} (T : Fin n → Fin m → Fin p → R) : Fin m → Fin n → Fin p → R :=
  fun j i k => T i j k

def rotL {n m p : Nat} (T : Fin n → Fin m → Fin p → R) : Fin p → Fin n → Fin m → R :=
  fun k i j => T i j k

def rotR {n m p : Nat} (T : Fin n → Fin m → Fin p → R) : Fin m → Fin p → Fin n → R :=
  fun j k i => T i j k

theorem rank_swap {n m p r : Nat} {T : Fin n → Fin m → Fin p → R}
    (hf : BilinRankLE (bil T) r) : BilinRankLE (bil (swT T)) r := by
  obtain ⟨u, v, w, hd⟩ := hf
  exact ⟨v, u, w, bil_decomp (fun j i k => by
    show T i j k = _
    rw [tensor_of_decomp hd i j k]
    exact sum_congr (fun t => by ring))⟩

theorem rank_rotL {n m p r : Nat} {T : Fin n → Fin m → Fin p → R}
    (hf : BilinRankLE (bil T) r) : BilinRankLE (bil (rotL T)) r := by
  obtain ⟨u, v, w, hd⟩ := hf
  exact ⟨w, u, v, bil_decomp (fun k i j => by
    show T i j k = _
    rw [tensor_of_decomp hd i j k]
    exact sum_congr (fun t => by ring))⟩

theorem rank_rotR {n m p r : Nat} {T : Fin n → Fin m → Fin p → R}
    (hf : BilinRankLE (bil T) r) : BilinRankLE (bil (rotR T)) r := by
  obtain ⟨u, v, w, hd⟩ := hf
  exact ⟨v, w, u, bil_decomp (fun j k i => by
    show T i j k = _
    rw [tensor_of_decomp hd i j k]
    exact sum_congr (fun t => by ring))⟩

omit [Neg R] [Sub R] [CRing R] in

theorem bil_congrT {n m p : Nat} {T T' : Fin n → Fin m → Fin p → R} (h : ∀ i j k, T i j k = T' i j k)
    (x : Fin n → R) (y : Fin m → R) (k : Fin p) : bil T x y k = bil T' x y k :=
  sum_congr (fun i => sum_congr (fun j => by rw [h i j k]))

omit [Neg R] [Sub R] [CRing R] in
theorem rank_congrT {n m p r : Nat} {T T' : Fin n → Fin m → Fin p → R} (h : ∀ i j k, T i j k = T' i j k)
    (hf : BilinRankLE (bil T) r) : BilinRankLE (bil T') r :=
  rank_congr (bil_congrT h) hf

theorem zc_sum : ∀ {r : Nat} (f : Fin r → Int), (zc (∑ t, f t) : R) = ∑ t, zc (f t)
  | 0, _ => rfl
  | r+1, f => by
    rw [sum_succ, zc_add, zc_sum (fun t => f (Fin.succ t))]
    rfl

theorem decomp_of_intT {n m p r : Nat} (TZ : Fin n → Fin m → Fin p → Int)
    (uZ : Fin r → Fin n → Int) (vZ : Fin r → Fin m → Int) (wZ : Fin r → Fin p → Int)
    (h : ∀ i j k, TZ i j k = ∑ t, uZ t i * vZ t j * wZ t k) :
    Decomp (bil (fun i j k => (zc (TZ i j k) : R))) (fun t i => zc (uZ t i)) (fun t j => zc (vZ t j))
      (fun t k => zc (wZ t k)) :=
  bil_decomp (fun i j k => by
    show (zc (TZ i j k) : R) = ∑ t, zc (uZ t i) * zc (vZ t j) * zc (wZ t k)
    rw [h i j k, zc_sum]
    exact sum_congr (fun t => by rw [zc_mul, zc_mul]))

end

def getI : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i+1 => getI l i

def getR : List (List Int) → Nat → List Int
  | [], _ => []
  | a :: _, 0 => a
  | _ :: l, t+1 => getR l t

def tab (L : List (List Int)) {r n : Nat} (t : Fin r) (i : Fin n) : Int := getI (getR L t.val) i.val

def intCheckT {n m p : Nat} (TZ : Fin n → Fin m → Fin p → Int) (r : Nat) (U V W : List (List Int)) : Bool :=
  allFin n (fun i => allFin m (fun j => allFin p (fun k =>
    decide (TZ i j k = ∑ t, tab U (r := r) t i * tab V t j * tab W t k))))

theorem intCheckT_sound {n m p r : Nat} {TZ : Fin n → Fin m → Fin p → Int} {U V W : List (List Int)}
    (h : intCheckT TZ r U V W = true) (i : Fin n) (j : Fin m) (k : Fin p) :
    TZ i j k = ∑ t, tab U (r := r) t i * tab V t j * tab W t k :=
  of_decide_eq_true (allFin_sound (allFin_sound (allFin_sound h i) j) k)

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [FieldOps F] [Fld F]

theorem rank_ge_out {n m p r : Nat} {f : (Fin n → F) → (Fin m → F) → Fin p → F}
    (hf : BilinRankLE f r) (X : Fin p → Fin n → F) (Y : Fin p → Fin m → F)
    (hXY : ∀ k l, f (X k) (Y k) l = ev k l) : p ≤ r := by
  obtain ⟨u, v, w, hd⟩ := hf
  cases Nat.lt_or_ge r p with
  | inr h => exact h
  | inl h =>
    exfalso
    obtain ⟨z, ⟨j, hj⟩, hz⟩ := exists_kernel w h
    apply hj
    have e1 : ∀ l, ev j l * z l = (∑ t, dot (u t) (X j) * dot (v t) (Y j) * w t l) * z l := by
      intro l
      rw [← hXY j l, hd]
    have e2 : z j = ∑ t, (dot (u t) (X j) * dot (v t) (Y j)) * ∑ l, w t l * z l := by
      rw [← dot_ev_left z j]
      show ∑ l, ev j l * z l = _
      rw [sum_congr e1, sum_assoc2]
    rw [e2]
    exact sum_eq_zero (fun t => by
      have e3 : (∑ l, w t l * z l) = 0 := hz t
      rw [e3, rmul_zero])

theorem rank_ge_in2 {n m p r : Nat} {f : (Fin n → F) → (Fin m → F) → Fin p → F}
    (hf : BilinRankLE f r) (X : Fin m → Fin n → F) (K : Fin m → Fin p)
    (hX : ∀ j y, f (X j) y (K j) = y j) : m ≤ r := by
  obtain ⟨u, v, w, hd⟩ := hf
  cases Nat.lt_or_ge r m with
  | inr h => exact h
  | inl h =>
    exfalso
    obtain ⟨y, ⟨j, hj⟩, hy⟩ := exists_kernel v h
    apply hj
    rw [← hX j y, hd]
    exact sum_eq_zero (fun t => by rw [hy t, rmul_zero, rzero_mul])

theorem rank_ge_in1 {n m p r : Nat} {f : (Fin n → F) → (Fin m → F) → Fin p → F}
    (hf : BilinRankLE f r) (Y : Fin n → Fin m → F) (K : Fin n → Fin p)
    (hY : ∀ i x, f x (Y i) (K i) = x i) : n ≤ r := by
  obtain ⟨u, v, w, hd⟩ := hf
  cases Nat.lt_or_ge r n with
  | inr h => exact h
  | inl h =>
    exfalso
    obtain ⟨x, ⟨i, hi⟩, hx⟩ := exists_kernel u h
    apply hi
    rw [← hY i x, hd]
    exact sum_eq_zero (fun t => by rw [hx t, rzero_mul, rzero_mul])

end

end LocalAlgebraRank.ReindexKit
