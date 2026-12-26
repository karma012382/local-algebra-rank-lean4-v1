import LocalAlgebraRank.Foundations.Field

/-!
# `LocalAlgebraRank.Foundations.Vec`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.Foundations

theorem skip_ne {n : Nat} (c : Fin (n+1)) (j : Fin n) : skip c j ≠ c := by
  intro h
  have hv := congrArg Fin.val h
  unfold skip at hv
  by_cases hj : j.val < c.val
  · rw [ite_eq_left hj] at hv
    exact Nat.lt_irrefl _ (hv ▸ hj)
  · rw [ite_eq_right hj] at hv
    exact hj (hv ▸ Nat.lt_succ_self j.val)

theorem skip_val {n : Nat} (c : Fin (n+1)) (j : Fin n) :
    (skip c j).val = j.val ∨ (skip c j).val = j.val + 1 := by
  unfold skip
  by_cases hj : j.val < c.val
  · rw [ite_eq_left hj]; exact Or.inl rfl
  · rw [ite_eq_right hj]; exact Or.inr rfl

theorem skip_inj {n : Nat} (c : Fin (n+1)) {i j : Fin n} (h : skip c i = skip c j) : i = j := by
  have hv := congrArg Fin.val h
  unfold skip at hv
  apply Fin.ext
  by_cases hi : i.val < c.val
  · by_cases hj : j.val < c.val
    · rw [ite_eq_left hi, ite_eq_left hj] at hv; exact hv
    · rw [ite_eq_left hi, ite_eq_right hj] at hv
      exfalso
      have e : i.val = j.val + 1 := hv
      have h1 : j.val + 1 < c.val := e ▸ hi
      exact hj (Nat.lt_trans (Nat.lt_succ_self _) h1)
  · by_cases hj : j.val < c.val
    · rw [ite_eq_right hi, ite_eq_left hj] at hv
      exfalso
      have e : i.val + 1 = j.val := hv
      have h1 : i.val + 1 < c.val := e ▸ hj
      exact hi (Nat.lt_trans (Nat.lt_succ_self _) h1)
    · rw [ite_eq_right hi, ite_eq_right hj] at hv
      exact Nat.succ.inj hv

theorem skip_fz {n : Nat} (j : Fin n) : skip (fz : Fin (n+1)) j = j.succ := by
  unfold skip
  rw [ite_eq_right (Nat.not_lt_zero _)]

section
variable {R : Type} [Add R] [∀ n, OfNat R n]

def sum : {n : Nat} → (Fin n → R) → R
  | 0, _ => 0
  | _+1, f => f fz + sum (fun i => f i.succ)

macro "∑ " i:ident ", " b:term:67 : term => `(sum (fun $i => $b))

theorem sum_succ {n : Nat} (f : Fin (n+1) → R) : ∑ i, f i = f fz + ∑ i, f (Fin.succ i) := rfl

theorem sum_congr : ∀ {n : Nat} {f g : Fin n → R}, (∀ i, f i = g i) → ∑ i, f i = ∑ i, g i
  | 0, _, _, _ => rfl
  | n+1, f, g, h => by
    rw [sum_succ, sum_succ, h fz, sum_congr (fun i => h i.succ)]

end

section
variable {R : Type} [Add R] [Mul R] [∀ n, OfNat R n]

def dot {n : Nat} (u x : Fin n → R) : R := ∑ i, u i * x i

def mv {a b : Nat} (M : Fin a → Fin b → R) (x : Fin b → R) : Fin a → R := fun i => dot (M i) x

def mvT {a b : Nat} (M : Fin a → Fin b → R) (u : Fin a → R) : Fin b → R := fun j => ∑ i, u i * M i j

def mm {a b c : Nat} (M : Fin a → Fin b → R) (N : Fin b → Fin c → R) : Fin a → Fin c → R :=
  fun i k => ∑ j, M i j * N j k

def ev {n : Nat} (i : Fin n) : Fin n → R := fun j => if j = i then 1 else 0

theorem dot_congr {n : Nat} {u u' x x' : Fin n → R} (hu : ∀ i, u i = u' i) (hx : ∀ i, x i = x' i) :
    dot u x = dot u' x' := sum_congr (fun i => by rw [hu i, hx i])

theorem mv_congr {a b : Nat} (M : Fin a → Fin b → R) {x y : Fin b → R} (h : ∀ j, x j = y j) (i : Fin a) :
    mv M x i = mv M y i := dot_congr (fun _ => rfl) h

end

section
variable {R : Type} [Add R] [Mul R] [Neg R] [Sub R] [∀ n, OfNat R n] [CRing R]

theorem sum_zero {n : Nat} : sum (fun _ : Fin n => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_succ, ih, CRing.zero_add]

theorem sum_eq_zero {n : Nat} {f : Fin n → R} (h : ∀ i, f i = 0) : ∑ i, f i = 0 :=
  (sum_congr h).trans sum_zero

theorem sum_add : ∀ {n : Nat} (f g : Fin n → R), ∑ i, (f i + g i) = ∑ i, f i + ∑ i, g i
  | 0, _, _ => (CRing.zero_add 0).symm
  | n+1, f, g => by
    rw [sum_succ, sum_succ, sum_succ, sum_add (fun i => f i.succ) (fun i => g i.succ),
      radd_add_add_comm]

theorem sum_mul_left : ∀ {n : Nat} (c : R) (f : Fin n → R), ∑ i, (c * f i) = c * ∑ i, f i
  | 0, c, _ => (rmul_zero c).symm
  | n+1, c, f => by
    rw [sum_succ, sum_succ, sum_mul_left c (fun i => f i.succ), rmul_add]

theorem sum_mul_right {n : Nat} (c : R) (f : Fin n → R) : ∑ i, (f i * c) = (∑ i, f i) * c := by
  rw [CRing.mul_comm, ← sum_mul_left]
  exact sum_congr (fun i => CRing.mul_comm _ _)

theorem sum_neg {n : Nat} (f : Fin n → R) : ∑ i, (-(f i)) = -(∑ i, f i) := by
  have h := sum_mul_left (-1) f
  have e : -(∑ i, f i) = -1 * ∑ i, f i := by ring
  rw [e, ← h]
  exact sum_congr (fun i => by ring)

theorem sum_sub {n : Nat} (f g : Fin n → R) : ∑ i, (f i - g i) = ∑ i, f i - ∑ i, g i := by
  rw [CRing.sub_eq, ← sum_neg, ← sum_add]
  exact sum_congr (fun i => CRing.sub_eq _ _)

theorem sum_comm : ∀ {m n : Nat} (f : Fin m → Fin n → R),
    ∑ i, ∑ j, f i j = ∑ j, ∑ i, f i j
  | 0, _, _ => sum_zero.symm
  | m+1, n, f => by
    rw [sum_succ, sum_comm (fun i j => f i.succ j), ← sum_add]
    rfl

theorem sum_ite_eq : ∀ {n : Nat} (i : Fin n) (f : Fin n → R),
    ∑ j, (if j = i then f j else 0) = f i
  | 0, i, _ => i.elim0
  | n+1, i, f => by
    rw [sum_succ]
    cases fin_cases0 i with
    | inl e =>
      rw [e, ite_eq_left rfl]
      have h : ∑ j, (if (Fin.succ j : Fin (n+1)) = fz then f (Fin.succ j) else 0) = 0 :=
        sum_eq_zero (fun j => ite_eq_right (succ_ne_fz j))
      rw [h, radd_zero]
    | inr e =>
      obtain ⟨k, e⟩ := e
      rw [e, ite_eq_right (fz_ne_succ k), CRing.zero_add]
      have h : ∑ j, (if (Fin.succ j : Fin (n+1)) = k.succ then f (Fin.succ j) else 0)
          = ∑ j, (if j = k then f (Fin.succ j) else 0) := by
        apply sum_congr
        intro j
        by_cases h1 : j = k
        · rw [ite_eq_left h1, ite_eq_left (congrArg Fin.succ h1)]
        · rw [ite_eq_right h1, ite_eq_right (succ_ne_succ h1)]
      rw [h]
      exact sum_ite_eq k (fun j => f j.succ)

theorem sum_ite_eq' {n : Nat} (i : Fin n) (f : Fin n → R) :
    ∑ j, (if i = j then f j else 0) = f i := by
  refine (sum_congr (fun j => ?_)).trans (sum_ite_eq i f)
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)]

theorem sum_skip : ∀ {n : Nat} (c : Fin (n+1)) (f : Fin (n+1) → R),
    ∑ i, f i = f c + ∑ j, f (skip c j)
  | 0, c, f => by
    cases fin_cases0 c with
    | inl e => rw [e]; rfl
    | inr e => obtain ⟨j, _⟩ := e; exact j.elim0
  | n+1, c, f => by
    cases fin_cases0 c with
    | inl e =>
      rw [e, sum_succ]
      exact congrArg (f fz + ·) (sum_congr (fun j => by rw [skip_fz]))
    | inr e =>
      obtain ⟨c', rfl⟩ := e
      rw [sum_succ, sum_skip c' (fun i => f i.succ), sum_succ (fun j => f (skip c'.succ j))]
      have h0 : skip c'.succ (fz : Fin (n+1)) = fz := by
        have hc : (fz : Fin (n+1)).val < c'.succ.val := Nat.succ_pos c'.val
        unfold skip; rw [ite_eq_left hc]
      have h1 : ∀ j : Fin n, skip c'.succ j.succ = (skip c' j).succ := by
        intro j; unfold skip
        by_cases hj : j.val < c'.val
        · have hc : j.succ.val < c'.succ.val := Nat.succ_lt_succ hj
          rw [ite_eq_left hc, ite_eq_left hj]; rfl
        · have hc : ¬ (j.succ.val < c'.succ.val) := fun h => hj (Nat.lt_of_succ_lt_succ h)
          rw [ite_eq_right hc, ite_eq_right hj]
      rw [h0, sum_congr (fun j => congrArg f (h1 j))]
      rw [← CRing.add_assoc, ← CRing.add_assoc, CRing.add_comm (f fz)]

theorem sum_single {n : Nat} (c : Fin n) (f : Fin n → R) (h : ∀ i, i ≠ c → f i = 0) :
    ∑ i, f i = f c := by
  refine (sum_congr (fun i => ?_)).trans (sum_ite_eq c f)
  by_cases e : i = c
  · rw [ite_eq_left e]
  · rw [ite_eq_right e, h i e]

theorem dot_comm {n : Nat} (u x : Fin n → R) : dot u x = dot x u :=
  sum_congr (fun _ => CRing.mul_comm _ _)

theorem dot_zero_right {n : Nat} (u : Fin n → R) : dot u (fun _ => 0) = 0 :=
  sum_eq_zero (fun _ => rmul_zero _)

theorem dot_zero_left {n : Nat} (x : Fin n → R) : dot (fun _ => 0) x = 0 :=
  sum_eq_zero (fun _ => rzero_mul _)

theorem dot_zero_of {n : Nat} {u x : Fin n → R} (h : ∀ i, x i = 0) : dot u x = 0 :=
  sum_eq_zero (fun i => by rw [h i, rmul_zero])

theorem dot_zero_of_left {n : Nat} {u x : Fin n → R} (h : ∀ i, u i = 0) : dot u x = 0 :=
  sum_eq_zero (fun i => by rw [h i, rzero_mul])

theorem dot_add_right {n : Nat} (u x y : Fin n → R) : dot u (fun i => x i + y i) = dot u x + dot u y := by
  unfold dot; rw [← sum_add]; exact sum_congr (fun i => rmul_add _ _ _)

theorem dot_add_left {n : Nat} (u v x : Fin n → R) : dot (fun i => u i + v i) x = dot u x + dot v x := by
  unfold dot; rw [← sum_add]; exact sum_congr (fun i => CRing.add_mul _ _ _)

theorem dot_smul_right {n : Nat} (c : R) (u x : Fin n → R) : dot u (fun i => c * x i) = c * dot u x := by
  unfold dot; rw [← sum_mul_left]; exact sum_congr (fun i => rmul_left_comm _ _ _)

theorem dot_smul_left {n : Nat} (c : R) (u x : Fin n → R) : dot (fun i => c * u i) x = c * dot u x := by
  unfold dot; rw [← sum_mul_left]; exact sum_congr (fun i => CRing.mul_assoc _ _ _)

theorem dot_sub_right {n : Nat} (u x y : Fin n → R) : dot u (fun i => x i - y i) = dot u x - dot u y := by
  unfold dot; rw [← sum_sub]; exact sum_congr (fun i => by ring)

theorem dot_neg_right {n : Nat} (u x : Fin n → R) : dot u (fun i => -(x i)) = -(dot u x) := by
  unfold dot; rw [← sum_neg]; exact sum_congr (fun i => rmul_neg _ _)

theorem dot_ev {n : Nat} (u : Fin n → R) (i : Fin n) : dot u (ev i) = u i := by
  unfold dot ev
  refine (sum_congr (fun j => ?_)).trans (sum_ite_eq i u)
  by_cases h : j = i
  · rw [ite_eq_left h, ite_eq_left h, rmul_one]
  · rw [ite_eq_right h, ite_eq_right h, rmul_zero]

theorem dot_ev_left {n : Nat} (x : Fin n → R) (i : Fin n) : dot (ev i) x = x i := by
  rw [dot_comm]; exact dot_ev x i

theorem dot_lin {n m : Nat} (u : Fin n → R) (c : Fin m → R) (b : Fin m → Fin n → R) :
    dot u (fun i => ∑ j, c j * b j i) = ∑ j, c j * dot u (b j) := by
  unfold dot
  have h1 : ∑ i, u i * ∑ j, c j * b j i = ∑ i, ∑ j, c j * (u i * b j i) :=
    sum_congr (fun i => by rw [← sum_mul_left]; exact sum_congr (fun j => rmul_left_comm _ _ _))
  rw [h1, sum_comm]
  exact sum_congr (fun j => sum_mul_left _ _)

theorem dot_mv {a b : Nat} (u : Fin a → R) (M : Fin a → Fin b → R) (x : Fin b → R) :
    dot u (mv M x) = dot (mvT M u) x := by
  unfold mv mvT dot
  have h1 : ∑ i, u i * ∑ j, M i j * x j = ∑ i, ∑ j, (u i * M i j) * x j :=
    sum_congr (fun i => by rw [← sum_mul_left]; exact sum_congr (fun j => (CRing.mul_assoc _ _ _).symm))
  rw [h1, sum_comm]
  exact sum_congr (fun j => sum_mul_right _ _)

theorem mv_mm {a b c : Nat} (M : Fin a → Fin b → R) (N : Fin b → Fin c → R) (x : Fin c → R) (i : Fin a) :
    mv (mm M N) x i = mv M (mv N x) i := by
  show dot (mm M N i) x = dot (M i) (mv N x)
  rw [dot_mv]
  rfl

theorem mv_add {a b : Nat} (M : Fin a → Fin b → R) (x y : Fin b → R) (i : Fin a) :
    mv M (fun j => x j + y j) i = mv M x i + mv M y i := dot_add_right _ _ _

theorem mv_smul {a b : Nat} (M : Fin a → Fin b → R) (c : R) (x : Fin b → R) (i : Fin a) :
    mv M (fun j => c * x j) i = c * mv M x i := dot_smul_right _ _ _

theorem mv_sub {a b : Nat} (M : Fin a → Fin b → R) (x y : Fin b → R) (i : Fin a) :
    mv M (fun j => x j - y j) i = mv M x i - mv M y i := dot_sub_right _ _ _

theorem mv_zero {a b : Nat} (M : Fin a → Fin b → R) (i : Fin a) : mv M (fun _ => 0) i = 0 :=
  dot_zero_right _

theorem mv_ev {a b : Nat} (M : Fin a → Fin b → R) (j : Fin b) (i : Fin a) : mv M (ev j) i = M i j :=
  dot_ev _ _

theorem ev_expand {n : Nat} (x : Fin n → R) (i : Fin n) : x i = ∑ j, x j * ev j i := by
  refine ((sum_congr (fun j => ?_)).trans (sum_ite_eq' i x)).symm
  show x j * (if i = j then 1 else 0) = if i = j then x j else 0
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h, rmul_one]
  · rw [ite_eq_right h, ite_eq_right h, rmul_zero]

end

end LocalAlgebraRank.Foundations
