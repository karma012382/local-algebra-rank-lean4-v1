import LocalAlgebraRank.Js2.Interp
import LocalAlgebraRank.Js2.Peel

/-!
# `LocalAlgebraRank.Js2.UpForm`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.Js2
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit LocalAlgebraRank.PencilKit LocalAlgebraRank.CyclicKit LocalAlgebraRank.NilPeel

section
variable {K : Type} [Field' K]

def jx0 (m : Nat) : Fin (m+3+2) := ⟨0, Nat.zero_lt_succ _⟩
def jx1 (m : Nat) : Fin (m+3+2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
def jx2 (m : Nat) : Fin (m+3+2) := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩
def jxT (m : Nat) : Fin (m+3+2) := ⟨m+1, Nat.add_lt_add_left (show 1 < 5 by decide) m⟩
def jxC (m : Nat) : Fin (m+3+2) := ⟨m+2, Nat.add_lt_add_left (show 2 < 5 by decide) m⟩
def jxE (m : Nat) : Fin (m+3+2) := ⟨m+3, Nat.add_lt_add_left (show 3 < 5 by decide) m⟩
def jxF (m : Nat) : Fin (m+3+2) := ⟨m+4, Nat.add_lt_add_left (show 4 < 5 by decide) m⟩

def mX (m : Nat) (x : Fin (m+3+2) → K) (i : Fin (m+3+2)) : K := if i.val < m+2 then x i else 0

def xa (m : Nat) (x : Fin (m+3+2) → K) : List K := flist (mX m x)

def fpt (m : Nat) (t : K) (i : Fin (m+3+2)) : K := if i.val < m+2 then fpw t i.val else 0

theorem mX_lt {m : Nat} (x : Fin (m+3+2) → K) {i : Fin (m+3+2)} (h : i.val < m+2) : mX m x i = x i :=
  ite_eq_left h
theorem mX_ge {m : Nat} (x : Fin (m+3+2) → K) {i : Fin (m+3+2)} (h : m+2 ≤ i.val) : mX m x i = 0 :=
  ite_eq_right (nnot_lt_of_le h)

theorem ev_self {n : Nat} (a : Fin n) : (ev a a : K) = 1 := ite_eq_left rfl
theorem ev_ne {n : Nat} {a i : Fin n} (h : i.val ≠ a.val) : (ev a i : K) = 0 :=
  ite_eq_right (fun e => h (congrArg Fin.val e))

theorem dot_fpt (m : Nat) (t : K) (x : Fin (m+3+2) → K) : LocalAlgebraRank.Foundations.dot (fpt m t) x = ps (xa m x) t := by
  unfold xa
  rw [ps_flist]
  show ∑ i, fpt m t i * x i = _
  refine sum_congr (fun i => ?_)
  show (if i.val < m+2 then fpw t i.val else 0) * x i = (if i.val < m+2 then x i else 0) * fpw t i.val
  by_cases h : i.val < m+2
  · rw [ite_eq_left h, ite_eq_left h, CRing.mul_comm]
  · rw [ite_eq_right h, ite_eq_right h, rzero_mul, rzero_mul]

theorem xa_coef {m : Nat} (x : Fin (m+3+2) → K) (i : Fin (m+3+2)) : coef (xa m x) i.val = mX m x i :=
  flist_coef _ i

theorem xa_deg {m : Nat} (x : Fin (m+3+2) → K) : DegLT (xa m x) (m+1+1) := fun k hk => by
  cases Nat.lt_or_ge k (m+3+2) with
  | inl h5 => exact (xa_coef x ⟨k, h5⟩).trans (mX_ge x hk)
  | inr h5 => exact flist_deg _ k h5

def zpre : Nat → List K → List K
  | 0, Q => Q
  | n+1, Q => (0 : K) :: zpre n Q

theorem conv1 : ∀ {e : Nat} (c : Fin e → K) (Q : List K) (k : Nat),
    coef (pmul (flist c) Q) k = ∑ i, c i * coef (zpre i.val Q) k
  | 0, _, _, k => coef_nil k
  | _+1, c, Q, k => by
    rw [show flist c = c fz :: flist (fun t => c t.succ) from rfl, coef_pmul_cons]
    show c fz * coef Q k + coef ((0 : K) :: pmul (flist (fun t => c t.succ)) Q) k
      = c fz * coef Q k + ∑ i, c i.succ * coef ((0 : K) :: zpre i.val Q) k
    refine congrArg (c fz * coef Q k + ·) ?_
    cases k with
    | zero => exact (sum_eq_zero (fun i => rmul_zero (c i.succ))).symm
    | succ k => exact conv1 (fun t => c t.succ) Q k

theorem conv0 : ∀ {e : Nat} (d : Fin e → K) (k : Nat), coef (flist d) k = ∑ j, d j * ind (some (j.val + 0)) k
  | 0, _, k => coef_nil k
  | _+1, d, 0 => by
    show d fz = d fz * 1 + ∑ j, d j.succ * (0 : K)
    rw [sum_eq_zero (fun j => rmul_zero (d j.succ)), radd_zero, rmul_one]
  | _+1, d, k+1 => by
    show coef (flist (fun t => d t.succ)) k = d fz * 0 + ∑ j, d j.succ * ind (some (j.val + 0)) k
    rw [rmul_zero, CRing.zero_add]
    exact conv0 (fun t => d t.succ) k

theorem conv2 : ∀ (n : Nat) {e : Nat} (d : Fin e → K) (k : Nat),
    coef (zpre n (flist d)) k = ∑ j, d j * ind (some (j.val + n)) k
  | 0, _, d, k => conv0 d k
  | _+1, _, d, 0 => (sum_eq_zero (fun j => rmul_zero (d j))).symm
  | n+1, _, d, k+1 => conv2 n d k

theorem conv {e e' : Nat} (c : Fin e → K) (d : Fin e' → K) (k : Nat) :
    coef (pmul (flist c) (flist d)) k = ∑ i, c i * ∑ j, d j * ind (some (j.val + i.val)) k := by
  rw [conv1]
  exact sum_congr (fun i => by rw [conv2])

theorem ind_XX {s i j k : Nat} (hi : i < s) (hj : j < s) (hk : k < s) :
    (ind (jprod s i j) k : K) = ind (some (i + j)) k := by
  cases Nat.lt_or_ge (i + j) s with
  | inl h => rw [jprod_XX h]
  | inr h => rw [jprod_XX_zero hi hj h, ind_none, ind_some_ne (fun e => nnot_le_of_lt hk (by rw [← e]; exact h))]

theorem ind_low_r {s i j k : Nat} (hi : i < s) (hj : s ≤ j) (hk : k < s) : (ind (jprod s i j) k : K) = 0 := by
  unfold jprod
  rw [ite_eq_right (nnot_le_of_lt hi), ite_eq_left hj]
  by_cases h : i + (j - s) < 2
  · rw [ite_eq_left h]
    exact ind_some_ne (fun e => nnot_le_of_lt hk (by rw [← e]; exact Nat.le_add_right s _))
  · rw [ite_eq_right h]; exact ind_none k

theorem ind_low_l {s i j k : Nat} (hi : s ≤ i) (hk : k < s) : (ind (jprod s i j) k : K) = 0 := by
  unfold jprod
  rw [ite_eq_left hi]
  by_cases hj : s ≤ j
  · rw [ite_eq_left hj]; exact ind_none k
  · rw [ite_eq_right hj]
    by_cases h : i - s + j < 2
    · rw [ite_eq_left h]
      exact ind_some_ne (fun e => nnot_le_of_lt hk (by rw [← e]; exact Nat.le_add_right s _))
    · rw [ite_eq_right h]; exact ind_none k

theorem jlow_term (m : Nat) (x y : Fin (m+3+2) → K) (i j kk : Fin (m+3+2)) (hk : kk.val < m+3) :
    x i * y j * jT K (m+3) i j kk
      = mX m x i * (mX m y j * ind (some (j.val + i.val)) kk.val)
        + ev (jxC m) i * ev (jx0 m) j * (x (jxC m) * y (jx0 m) * ind (some (m+2)) kk.val)
        + ev (jx0 m) i * ev (jxC m) j * (x (jx0 m) * y (jxC m) * ind (some (m+2)) kk.val) := by
  rw [jT_ind]
  cases Nat.lt_or_ge i.val (m+3) with
  | inr hi3 =>
    have h1 : i.val ≠ (jxC m).val := fun e => by
      rw [e] at hi3; exact nnot_le_of_lt (Nat.lt_succ_self (m+2)) hi3
    have h2 : i.val ≠ (jx0 m).val := fun e => by
      rw [e] at hi3; exact nnot_le_of_lt (Nat.zero_lt_succ (m+2)) hi3
    rw [ind_low_l hi3 hk, mX_ge x (Nat.le_trans (Nat.le_succ _) hi3), ev_ne h1, ev_ne h2]
    ring
  | inl hi3 =>
    cases Nat.lt_or_ge j.val (m+3) with
    | inr hj3 =>
      have h1 : j.val ≠ (jxC m).val := fun e => by
        rw [e] at hj3; exact nnot_le_of_lt (Nat.lt_succ_self (m+2)) hj3
      have h2 : j.val ≠ (jx0 m).val := fun e => by
        rw [e] at hj3; exact nnot_le_of_lt (Nat.zero_lt_succ (m+2)) hj3
      rw [ind_low_r hi3 hj3 hk, mX_ge y (Nat.le_trans (Nat.le_succ _) hj3), ev_ne h1, ev_ne h2]
      ring
    | inl hj3 =>
      rw [ind_XX hi3 hj3 hk]
      cases Nat.lt_or_ge i.val (m+2) with
      | inl hi2 =>
        have hiC : i.val ≠ (jxC m).val := fun e => by rw [e] at hi2; exact Nat.lt_irrefl _ hi2
        cases Nat.lt_or_ge j.val (m+2) with
        | inl hj2 =>
          have hjC : j.val ≠ (jxC m).val := fun e => by rw [e] at hj2; exact Nat.lt_irrefl _ hj2
          rw [mX_lt x hi2, mX_lt y hj2, ev_ne hiC, ev_ne hjC, Nat.add_comm j.val i.val]
          ring
        | inr hj2 =>
          have hjv : j = jxC m := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hj3) hj2)
          subst hjv
          have h0C : (jxC m).val ≠ (jx0 m).val := fun e => Nat.noConfusion e
          rw [mX_lt x hi2, mX_ge y (Nat.le_refl _), ev_ne hiC, ev_self, ev_ne h0C]
          by_cases hi0 : i.val = 0
          · have hiv : i = jx0 m := Fin.ext hi0
            subst hiv
            have e : (jx0 m).val + (jxC m).val = m+2 := Nat.zero_add _
            rw [e, ev_self]
            ring
          · have h' : m + 3 ≤ i.val + (m+2) := by lin [i.val, m] using Nat.pos_of_ne_zero hi0
            have hne : i.val + (jxC m).val ≠ kk.val := fun e =>
              nnot_le_of_lt hk (by rw [← e]; exact h')
            rw [ind_some_ne hne, ev_ne (show i.val ≠ (jx0 m).val from hi0)]
            ring
      | inr hi2 =>
        have hiv : i = jxC m := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hi3) hi2)
        subst hiv
        have h0C : (jxC m).val ≠ (jx0 m).val := fun e => Nat.noConfusion e
        rw [mX_ge x (Nat.le_refl _), ev_self, ev_ne h0C]
        cases Nat.lt_or_ge j.val (m+2) with
        | inl hj2 =>
          have hjC : j.val ≠ (jxC m).val := fun e => by rw [e] at hj2; exact Nat.lt_irrefl _ hj2
          rw [ev_ne hjC]
          by_cases hj0 : j.val = 0
          · have hjv : j = jx0 m := Fin.ext hj0
            subst hjv
            rw [ev_self]
            show x (jxC m) * y (jx0 m) * ind (some (m + 2)) kk.val = _
            ring
          · have h' : m + 3 ≤ m + 2 + j.val := by lin [j.val, m] using Nat.pos_of_ne_zero hj0
            have hne : (jxC m).val + j.val ≠ kk.val := fun e =>
              nnot_le_of_lt hk (by rw [← e]; exact h')
            rw [ind_some_ne hne, ev_ne (show j.val ≠ (jx0 m).val from hj0)]
            ring
        | inr hj2 =>
          have hjv : j = jxC m := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hj3) hj2)
          subst hjv
          have h' : m + 3 ≤ m + 2 + (m + 2) := by lin [m]
          have hne : (jxC m).val + (jxC m).val ≠ kk.val := fun e =>
            nnot_le_of_lt hk (by rw [← e]; exact h')
          rw [ind_some_ne hne, ev_ne h0C]
          ring

theorem sum2_add3 {n : Nat} (A B C : Fin n → Fin n → K) :
    ∑ i, ∑ j, (A i j + B i j + C i j) = (∑ i, ∑ j, A i j) + (∑ i, ∑ j, B i j) + (∑ i, ∑ j, C i j) := by
  have e1 : ∀ i, ∑ j, (A i j + B i j + C i j) = (∑ j, A i j) + (∑ j, B i j) + ∑ j, C i j := fun i => by
    rw [sum_add (fun j => A i j + B i j) (fun j => C i j), sum_add (fun j => A i j) (fun j => B i j)]
  rw [sum_congr e1, sum_add (fun i => (∑ j, A i j) + ∑ j, B i j) (fun i => ∑ j, C i j),
    sum_add (fun i => ∑ j, A i j) (fun i => ∑ j, B i j)]

theorem sum2_ev {n : Nat} (a b : Fin n) (c : K) : ∑ i, ∑ j, ev a i * ev b j * c = c := by
  have e1 : ∀ i, ∑ j, ev a i * ev b j * c = ev a i * c := fun i => by
    have e2 : ∀ j, ev a i * ev b j * c = ev b j * (ev a i * c) := fun j => by ring
    rw [sum_congr e2]
    exact dot_ev_left (fun _ => ev a i * c) b
  rw [sum_congr e1]
  exact dot_ev_left (fun _ => c) a

theorem jlow (m : Nat) (x y : Fin (m+3+2) → K) (kk : Fin (m+3+2)) (hk : kk.val < m+3) :
    bil (jT K (m+3)) x y kk = coef (pmul (xa m x) (xa m y)) kk.val
      + ind (some (m+2)) kk.val * (x (jxC m) * y (jx0 m) + x (jx0 m) * y (jxC m)) := by
  show ∑ i, ∑ j, x i * y j * jT K (m+3) i j kk = _
  rw [sum_congr (fun i => sum_congr (fun j => jlow_term m x y i j kk hk)), sum2_add3, sum2_ev, sum2_ev]
  unfold xa
  rw [conv]
  rw [sum_congr (fun i => sum_mul_left (mX m x i) (fun j => mX m y j * ind (some (j.val + i.val)) kk.val))]
  ring

def r0 : Fin 4 := ⟨0, by decide⟩
def r1 : Fin 4 := ⟨1, by decide⟩
def r2 : Fin 4 := ⟨2, by decide⟩
def r3 : Fin 4 := ⟨3, by decide⟩

theorem sum4 (f : Fin 4 → K) : ∑ i, f i = f r0 + f r1 + f r2 + f r3 := by
  show f r0 + (f r1 + (f r2 + (f r3 + 0))) = _
  rw [radd_zero, ← CRing.add_assoc, ← CRing.add_assoc]

theorem j22_2 (x y : Fin 4 → K) : bil (jT K 2) x y r2 = x r0 * y r2 + x r2 * y r0 := by
  show ∑ i, ∑ j, x i * y j * jT K 2 i j r2 = _
  rw [sum4, sum4, sum4, sum4, sum4]
  show (((((((x r0 * y r0 * 0) + x r0 * y r1 * 0) + x r0 * y r2 * 1) + x r0 * y r3 * 0)) + ((((x r1 * y r0 * 0) + x r1 * y r1 * 0) + x r1 * y r2 * 0) + x r1 * y r3 * 0)) + ((((x r2 * y r0 * 1) + x r2 * y r1 * 0) + x r2 * y r2 * 0) + x r2 * y r3 * 0)) + ((((x r3 * y r0 * 0) + x r3 * y r1 * 0) + x r3 * y r2 * 0) + x r3 * y r3 * 0) = _
  repeat rw [rmul_zero]
  repeat rw [radd_zero]
  repeat rw [CRing.zero_add]
  repeat rw [rmul_one]

theorem j22_3 (x y : Fin 4 → K) : bil (jT K 2) x y r3 = x r0 * y r3 + x r1 * y r2 + x r2 * y r1 + x r3 * y r0 := by
  show ∑ i, ∑ j, x i * y j * jT K 2 i j r3 = _
  rw [sum4, sum4, sum4, sum4, sum4]
  show (((((((x r0 * y r0 * 0) + x r0 * y r1 * 0) + x r0 * y r2 * 0) + x r0 * y r3 * 1)) + ((((x r1 * y r0 * 0) + x r1 * y r1 * 0) + x r1 * y r2 * 1) + x r1 * y r3 * 0)) + ((((x r2 * y r0 * 0) + x r2 * y r1 * 1) + x r2 * y r2 * 0) + x r2 * y r3 * 0)) + ((((x r3 * y r0 * 1) + x r3 * y r1 * 0) + x r3 * y r2 * 0) + x r3 * y r3 * 0) = _
  repeat rw [rmul_zero]
  repeat rw [radd_zero]
  repeat rw [CRing.zero_add]
  repeat rw [rmul_one]

theorem sk_lt' {s v : Nat} (h : v < s) : sk s v = v := ite_eq_left h
theorem sk_ge' {s v : Nat} (h : s ≤ v) : sk s v = v + 1 := ite_eq_right (nnot_lt_of_le h)

theorem mvP_at (s : Nat) (x : Fin (s+2+1) → K) (k : Fin (s+2)) (k' : Fin (s+2+1)) (h : sk s k.val = k'.val) :
    mv (peelP s) x k = x k' :=
  (mv_peelP s x k).trans (congrArg x (Fin.ext ((skip_top_val s k).trans h)))

theorem jeps_gen : ∀ (s : Nat), 2 ≤ s → ∀ (x y : Fin (s+2) → K) (k0 k₁ kS kS1 : Fin (s+2)),
    k0.val = 0 → k₁.val = 1 → kS.val = s → kS1.val = s+1 →
    bil (jT K s) x y kS = x k0 * y kS + x kS * y k0 ∧
    bil (jT K s) x y kS1 = x k0 * y kS1 + x k₁ * y kS + x kS * y k₁ + x kS1 * y k0
  | 0, h, _, _, _, _, _, _, _, _, _, _ => absurd h (by decide)
  | 1, h, _, _, _, _, _, _, _, _, _, _ => absurd h (by decide)
  | 2, _, x, y, k0, k₁, kS, kS1, h0, h1, hS, hS1 => by
    have e0 : k0 = r0 := Fin.ext h0
    have e1 : k₁ = r1 := Fin.ext h1
    have e2 : kS = r2 := Fin.ext hS
    have e3 : kS1 = r3 := Fin.ext hS1
    subst e0 e1 e2 e3
    exact ⟨j22_2 x y, j22_3 x y⟩
  | s+3, _, x, y, k0, k₁, kS, kS1, h0, h1, hS, hS1 => by
    have hs : 2 ≤ s+2 := Nat.le_add_left 2 s
    have ih := jeps_gen (s+2) hs (mv (peelP (s+2)) x) (mv (peelP (s+2)) y)
      ⟨0, Nat.zero_lt_succ _⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
      ⟨s+2, Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩ ⟨s+3, Nat.lt_succ_self _⟩ rfl rfl rfl rfl
    have m0 : ∀ z : Fin (s+3+2) → K, mv (peelP (s+2)) z ⟨0, Nat.zero_lt_succ _⟩ = z k0 := fun z =>
      mvP_at (s+2) z _ k0 ((sk_lt' (Nat.zero_lt_succ _)).trans h0.symm)
    have m1 : ∀ z : Fin (s+3+2) → K, mv (peelP (s+2)) z ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ = z k₁ :=
      fun z => mvP_at (s+2) z _ k₁ ((sk_lt' (Nat.succ_lt_succ (Nat.zero_lt_succ _))).trans h1.symm)
    have mS : ∀ z : Fin (s+3+2) → K, mv (peelP (s+2)) z ⟨s+2, Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩ = z kS :=
      fun z => mvP_at (s+2) z _ kS ((sk_ge' (Nat.le_refl _)).trans hS.symm)
    have mS1 : ∀ z : Fin (s+3+2) → K, mv (peelP (s+2)) z ⟨s+3, Nat.lt_succ_self _⟩ = z kS1 :=
      fun z => mvP_at (s+2) z _ kS1 ((sk_ge' (Nat.le_succ _)).trans hS1.symm)
    have hA := peelP_hom (K := K) (s+2) hs x y ⟨s+2, Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩
    have hB := peelP_hom (K := K) (s+2) hs x y ⟨s+3, Nat.lt_succ_self _⟩
    rw [mS, ih.1, m0, m0, mS, mS] at hA
    rw [mS1, ih.2, m0, m0, m1, m1, mS, mS, mS1, mS1] at hB
    exact ⟨hA, hB⟩

theorem jeps (m : Nat) (x y : Fin (m+3+2) → K) :
    bil (jT K (m+3)) x y (jxE m) = x (jx0 m) * y (jxE m) + x (jxE m) * y (jx0 m) :=
  (jeps_gen (m+3) (Nat.le_add_left 2 (m+1)) x y (jx0 m) (jx1 m) (jxE m) (jxF m) rfl rfl rfl rfl).1

theorem jxeps (m : Nat) (x y : Fin (m+3+2) → K) :
    bil (jT K (m+3)) x y (jxF m) = x (jx0 m) * y (jxF m) + x (jx1 m) * y (jxE m)
      + x (jxE m) * y (jx1 m) + x (jxF m) * y (jx0 m) :=
  (jeps_gen (m+3) (Nat.le_add_left 2 (m+1)) x y (jx0 m) (jx1 m) (jxE m) (jxF m) rfl rfl rfl rfl).2

theorem coef_pmul_succ (a : K) (p q : List K) (k : Nat) :
    coef (pmul (a :: p) q) (k+1) = a * coef q (k+1) + coef (pmul p q) k := coef_pmul_cons a p q (k+1)

theorem coef_pmul_zero' (a : K) (p q : List K) : coef (pmul (a :: p) q) 0 = a * coef q 0 := by
  rw [coef_pmul_cons]; exact radd_zero _

theorem xa_c0 (m : Nat) (x y : Fin (m+3+2) → K) : coef (pmul (xa m x) (xa m y)) 0 = x (jx0 m) * y (jx0 m) := by
  show coef (pmul (mX m x (jx0 m) :: flist (fun t => mX m x t.succ)) (xa m y)) 0 = _
  rw [coef_pmul_zero']
  show mX m x (jx0 m) * coef (xa m y) (jx0 m).val = _
  rw [xa_coef y (jx0 m), mX_lt x (i := jx0 m) (Nat.zero_lt_succ _), mX_lt y (i := jx0 m) (Nat.zero_lt_succ _)]

theorem xa_c1 (m : Nat) (x y : Fin (m+3+2) → K) :
    coef (pmul (xa m x) (xa m y)) 1 = x (jx0 m) * y (jx1 m) + x (jx1 m) * y (jx0 m) := by
  show coef (pmul (mX m x (jx0 m) :: mX m x (jx1 m) :: flist (fun t => mX m x t.succ.succ)) (xa m y)) 1 = _
  rw [coef_pmul_succ, coef_pmul_zero']
  show mX m x (jx0 m) * coef (xa m y) (jx1 m).val + mX m x (jx1 m) * coef (xa m y) (jx0 m).val = _
  rw [xa_coef y (jx0 m), xa_coef y (jx1 m),
    mX_lt x (i := jx0 m) (Nat.zero_lt_succ _), mX_lt y (i := jx0 m) (Nat.zero_lt_succ _),
    mX_lt x (i := jx1 m) (Nat.succ_lt_succ (Nat.zero_lt_succ _)), mX_lt y (i := jx1 m) (Nat.succ_lt_succ (Nat.zero_lt_succ _))]

theorem xa_c2 (m : Nat) (x y : Fin (m+3+2) → K) :
    coef (pmul (xa m x) (xa m y)) 2 = x (jx0 m) * mX m y (jx2 m) + x (jx1 m) * y (jx1 m) + mX m x (jx2 m) * y (jx0 m) := by
  show coef (pmul (mX m x (jx0 m) :: mX m x (jx1 m) :: mX m x (jx2 m) :: flist (fun t => mX m x t.succ.succ.succ))
    (xa m y)) 2 = _
  rw [coef_pmul_succ, coef_pmul_succ, coef_pmul_zero']
  show mX m x (jx0 m) * coef (xa m y) (jx2 m).val + (mX m x (jx1 m) * coef (xa m y) (jx1 m).val
    + mX m x (jx2 m) * coef (xa m y) (jx0 m).val) = _
  rw [xa_coef y (jx0 m), xa_coef y (jx1 m), xa_coef y (jx2 m),
    mX_lt x (i := jx0 m) (Nat.zero_lt_succ _), mX_lt y (i := jx0 m) (Nat.zero_lt_succ _),
    mX_lt x (i := jx1 m) (Nat.succ_lt_succ (Nat.zero_lt_succ _)), mX_lt y (i := jx1 m) (Nat.succ_lt_succ (Nat.zero_lt_succ _))]
  ring

theorem jlow2 (m : Nat) (x y : Fin (m+3+2) → K) :
    bil (jT K (m+3)) x y (jx2 m) = x (jx0 m) * y (jx2 m) + x (jx1 m) * y (jx1 m) + x (jx2 m) * y (jx0 m) := by
  rw [jlow m x y (jx2 m) (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))]
  show coef (pmul (xa m x) (xa m y)) 2 + _ = _
  rw [xa_c2]
  cases m with
  | zero =>
    rw [mX_ge x (i := jx2 0) (Nat.le_refl 2), mX_ge y (i := jx2 0) (Nat.le_refl 2)]
    show _ + (ind (some 2) 2 : K) * _ = _
    rw [ind_some_self]
    show x (jx0 0) * 0 + x (jx1 0) * y (jx1 0) + 0 * y (jx0 0) + 1 * (x (jx2 0) * y (jx0 0) + x (jx0 0) * y (jx2 0)) = _
    ring
  | succ m =>
    rw [mX_lt x (i := jx2 (m+1)) (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))),
      mX_lt y (i := jx2 (m+1)) (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))]
    rw [ind_some_ne (show m + 1 + 2 ≠ (jx2 (m+1)).val from fun e => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj e)))]
    ring

end
end LocalAlgebraRank.Js2
