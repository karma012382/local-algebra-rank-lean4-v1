import LocalAlgebraRank.Js2.UpForm

/-!
# `LocalAlgebraRank.Js2.Upper`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

namespace LocalAlgebraRank.Js2
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit LocalAlgebraRank.PencilKit LocalAlgebraRank.CyclicKit LocalAlgebraRank.NilPeel

section
variable {K : Type} [Field' K]

def wv (m : Nat) (low : Nat → K) (e0 ex : K) (k : Fin (m+3+2)) : K :=
  if k.val < m+3 then low k.val else if k.val = m+3 then e0 else low 2 + ex

theorem wv_low (m : Nat) (low : Nat → K) (e0 ex : K) (k : Fin (m+3+2)) (h : k.val < m+3) :
    wv m low e0 ex k = low k.val := ite_eq_left h

theorem wv_E (m : Nat) (low : Nat → K) (e0 ex : K) : wv m low e0 ex (jxE m) = e0 := by
  show (if m+3 < m+3 then low (m+3) else if m+3 = m+3 then e0 else low 2 + ex) = e0
  rw [ite_eq_right (Nat.lt_irrefl _)]
  exact ite_eq_left rfl

theorem wv_F (m : Nat) (low : Nat → K) (e0 ex : K) : wv m low e0 ex (jxF m) = low 2 + ex := by
  show (if m+3+1 < m+3 then low (m+3+1) else if m+3+1 = m+3 then e0 else low 2 + ex) = low 2 + ex
  rw [ite_eq_right (nnot_lt_of_le (Nat.le_succ (m+3)))]
  exact ite_eq_right (Nat.succ_ne_self _)

def fA1 (m : Nat) : Fin (m+3+2) → K := fun i => ev (jx1 m) i - ev (jxE m) i
def fA3 (m : Nat) : Fin (m+3+2) → K := fun i => ev (jxF m) i - ev (jx2 m) i
def fA01 (m : Nat) : Fin (m+3+2) → K := fun i => ev (jx0 m) i + (ev (jx1 m) i - ev (jxE m) i)
def fA02 (m : Nat) : Fin (m+3+2) → K := fun i => ev (jx0 m) i + ev (jxE m) i

theorem dA1 (m : Nat) (x : Fin (m+3+2) → K) : LocalAlgebraRank.Foundations.dot (fA1 m) x = x (jx1 m) - x (jxE m) := by
  unfold fA1; rw [dot_comm, dot_sub_right, dot_ev, dot_ev]
theorem dA3 (m : Nat) (x : Fin (m+3+2) → K) : LocalAlgebraRank.Foundations.dot (fA3 m) x = x (jxF m) - x (jx2 m) := by
  unfold fA3; rw [dot_comm, dot_sub_right, dot_ev, dot_ev]
theorem dA01 (m : Nat) (x : Fin (m+3+2) → K) :
    LocalAlgebraRank.Foundations.dot (fA01 m) x = x (jx0 m) + (x (jx1 m) - x (jxE m)) := by
  unfold fA01; rw [dot_comm, dot_add_right, dot_sub_right, dot_ev, dot_ev, dot_ev]
theorem dA02 (m : Nat) (x : Fin (m+3+2) → K) : LocalAlgebraRank.Foundations.dot (fA02 m) x = x (jx0 m) + x (jxE m) := by
  unfold fA02; rw [dot_comm, dot_add_right, dot_ev, dot_ev]

def u10 (m : Nat) (t : Fin 10) : Fin (m+3+2) → K :=
  match t.val with
  | 0 => ev (jx0 m) | 1 => fA1 m | 2 => ev (jxE m) | 3 => fA01 m | 4 => fA02 m
  | 5 => ev (jx0 m) | 6 => fA3 m | 7 => ev (jxC m) | 8 => ev (jx0 m) | _ => ev (jxT m)

def v10 (m : Nat) (t : Fin 10) : Fin (m+3+2) → K :=
  match t.val with
  | 0 => ev (jx0 m) | 1 => fA1 m | 2 => ev (jxE m) | 3 => fA01 m | 4 => fA02 m
  | 5 => fA3 m | 6 => ev (jx0 m) | 7 => ev (jx0 m) | 8 => ev (jxC m) | _ => ev (jxT m)

def low10 (m : Nat) {M : Nat} (p : Fin M → K) (t : Fin 10) (k : Nat) : K :=
  match t.val with
  | 0 => coef (hL0 (plin p)) k - (coef (hL1 (plin p)) k + coef (hL1 (plin p)) k)
  | 1 => -(coef (hL1 (plin p)) k)
  | 2 => -(coef (hL1 (plin p)) k)
  | 3 => coef (hL1 (plin p)) k
  | 4 => coef (hL1 (plin p)) k
  | 5 => 0
  | 6 => 0
  | 7 => ind (some (m+2)) k
  | 8 => ind (some (m+2)) k
  | _ => coef (hH (plin p)) k

def e010 (t : Fin 10) : K := match t.val with | 0 => -1 | 2 => -1 | 4 => 1 | _ => 0

def ex10 (t : Fin 10) : K := match t.val with | 1 => -1 | 2 => 1 | 5 => 1 | 6 => 1 | _ => 0

def Gpts (m : Nat) {M : Nat} (p : Fin M → K) (x y : Fin (m+3+2) → K) (k : Fin (m+3+2)) : K :=
  ∑ l, LocalAlgebraRank.Foundations.dot (fpt m (p l)) x * LocalAlgebraRank.Foundations.dot (fpt m (p l)) y * wv m (fun j => coef (hLp p l) j) 0 0 k

def G10 (m : Nat) {M : Nat} (p : Fin M → K) (x y : Fin (m+3+2) → K) (k : Fin (m+3+2)) : K :=
  ∑ t, LocalAlgebraRank.Foundations.dot (u10 m t) x * LocalAlgebraRank.Foundations.dot (v10 m t) y * wv m (low10 m p t) (e010 t) (ex10 t) k

theorem g10_expand (m : Nat) (x y : Fin (m+3+2) → K) (c : Fin 10 → K) :
    ∑ t, LocalAlgebraRank.Foundations.dot (u10 m t) x * LocalAlgebraRank.Foundations.dot (v10 m t) y * c t =
      x (jx0 m) * y (jx0 m) * c ⟨0, by decide⟩
      + ((x (jx1 m) - x (jxE m)) * (y (jx1 m) - y (jxE m)) * c ⟨1, by decide⟩
      + (x (jxE m) * y (jxE m) * c ⟨2, by decide⟩
      + ((x (jx0 m) + (x (jx1 m) - x (jxE m))) * (y (jx0 m) + (y (jx1 m) - y (jxE m))) * c ⟨3, by decide⟩
      + ((x (jx0 m) + x (jxE m)) * (y (jx0 m) + y (jxE m)) * c ⟨4, by decide⟩
      + (x (jx0 m) * (y (jxF m) - y (jx2 m)) * c ⟨5, by decide⟩
      + ((x (jxF m) - x (jx2 m)) * y (jx0 m) * c ⟨6, by decide⟩
      + (x (jxC m) * y (jx0 m) * c ⟨7, by decide⟩
      + (x (jx0 m) * y (jxC m) * c ⟨8, by decide⟩
      + (x (jxT m) * y (jxT m) * c ⟨9, by decide⟩ + 0))))))))) := by
  show LocalAlgebraRank.Foundations.dot (ev (jx0 m)) x * LocalAlgebraRank.Foundations.dot (ev (jx0 m)) y * c ⟨0, by decide⟩
    + (LocalAlgebraRank.Foundations.dot (fA1 m) x * LocalAlgebraRank.Foundations.dot (fA1 m) y * c ⟨1, by decide⟩
    + (LocalAlgebraRank.Foundations.dot (ev (jxE m)) x * LocalAlgebraRank.Foundations.dot (ev (jxE m)) y * c ⟨2, by decide⟩
    + (LocalAlgebraRank.Foundations.dot (fA01 m) x * LocalAlgebraRank.Foundations.dot (fA01 m) y * c ⟨3, by decide⟩
    + (LocalAlgebraRank.Foundations.dot (fA02 m) x * LocalAlgebraRank.Foundations.dot (fA02 m) y * c ⟨4, by decide⟩
    + (LocalAlgebraRank.Foundations.dot (ev (jx0 m)) x * LocalAlgebraRank.Foundations.dot (fA3 m) y * c ⟨5, by decide⟩
    + (LocalAlgebraRank.Foundations.dot (fA3 m) x * LocalAlgebraRank.Foundations.dot (ev (jx0 m)) y * c ⟨6, by decide⟩
    + (LocalAlgebraRank.Foundations.dot (ev (jxC m)) x * LocalAlgebraRank.Foundations.dot (ev (jx0 m)) y * c ⟨7, by decide⟩
    + (LocalAlgebraRank.Foundations.dot (ev (jx0 m)) x * LocalAlgebraRank.Foundations.dot (ev (jxC m)) y * c ⟨8, by decide⟩
    + (LocalAlgebraRank.Foundations.dot (ev (jxT m)) x * LocalAlgebraRank.Foundations.dot (ev (jxT m)) y * c ⟨9, by decide⟩ + 0))))))))) = _
  rw [dA1, dA1, dA01, dA01, dA02, dA02, dA3, dA3]
  repeat rw [dot_ev_left]

theorem low5 (x0 y0 x1 y1 xE yE L0 L1 R : K) :
    x0 * y0 * (L0 - (L1 + L1)) + ((x1 - xE) * (y1 - yE) * -L1 + (xE * yE * -L1
      + ((x0 + (x1 - xE)) * (y0 + (y1 - yE)) * L1 + ((x0 + xE) * (y0 + yE) * L1 + R))))
    = x0 * y0 * L0 + ((x0 * y1 + x1 * y0) * L1 + R) := by ring

theorem glue (a b S c i u v : K) : a + (b + (S + c)) + i * (u + v) = S + (a + (b + (u * i + (v * i + (c + 0))))) := by
  ring

theorem low_glue (x0 y0 x1 y1 xE yE xF yF x2 y2 xC yC xT yT L0 L1 H S i : K) :
    x0 * y0 * L0 + ((x0 * y1 + x1 * y0) * L1 + (S + xT * yT * H)) + i * (xC * y0 + x0 * yC)
    = S + (x0 * y0 * (L0 - (L1 + L1)) + ((x1 - xE) * (y1 - yE) * -L1 + (xE * yE * -L1
      + ((x0 + (x1 - xE)) * (y0 + (y1 - yE)) * L1 + ((x0 + xE) * (y0 + yE) * L1
      + (x0 * (yF - y2) * 0 + ((xF - x2) * y0 * 0 + (xC * y0 * i + (x0 * yC * i + (xT * yT * H + 0)))))))))) := by
  rw [low5, rmul_zero, rmul_zero, CRing.zero_add, CRing.zero_add]
  exact glue _ _ _ _ _ _ _

theorem eps_glue (x0 y0 x1 y1 xE yE xF yF x2 y2 xC yC xT yT : K) :
    x0 * yE + xE * y0
    = 0 + (x0 * y0 * -1 + ((x1 - xE) * (y1 - yE) * 0 + (xE * yE * -1
      + ((x0 + (x1 - xE)) * (y0 + (y1 - yE)) * 0 + ((x0 + xE) * (y0 + yE) * 1
      + (x0 * (yF - y2) * 0 + ((xF - x2) * y0 * 0 + (xC * y0 * 0 + (x0 * yC * 0 + (xT * yT * 0 + 0)))))))))) := by
  repeat rw [rmul_zero]
  repeat rw [CRing.zero_add]
  ring

theorem xeps_glue (x0 y0 x1 y1 xE yE xF yF x2 y2 xC yC xT yT : K) :
    x0 * yF + x1 * yE + xE * y1 + xF * y0
    = x0 * y2 + x1 * y1 + x2 * y0 + (x0 * y0 * 0 + ((x1 - xE) * (y1 - yE) * -1 + (xE * yE * 1
      + ((x0 + (x1 - xE)) * (y0 + (y1 - yE)) * 0 + ((x0 + xE) * (y0 + yE) * 0
      + (x0 * (yF - y2) * 1 + ((xF - x2) * y0 * 1 + (xC * y0 * 0 + (x0 * yC * 0 + (xT * yT * 0 + 0)))))))))) := by
  repeat rw [rmul_zero]
  repeat rw [CRing.zero_add]
  ring

theorem idx_top (m : Nat) : 2 * m + 2 = m + 1 + (m + 1) := by
  rw [Nat.two_mul]
  show Nat.succ (m + m + 1) = Nat.succ (m + 1 + m)
  rw [Nat.add_right_comm m 1 m]

theorem coef_top (m : Nat) (x y : Fin (m+3+2) → K) :
    coef (pmul (xa m x) (xa m y)) (2 * m + 2) = x (jxT m) * y (jxT m) := by
  rw [idx_top m, coef_pmul_top (xa m y) (xa_deg y) (xa m x) (xa_deg x)]
  show coef (xa m x) (jxT m).val * coef (xa m y) (jxT m).val = _
  rw [xa_coef, xa_coef, mX_lt x (i := jxT m) (Nat.lt_succ_self _), mX_lt y (i := jxT m) (Nat.lt_succ_self _)]

theorem xa_pdeg (m : Nat) (x y : Fin (m+3+2) → K) : DegLT (pmul (xa m x) (xa m y)) (2 * m + 3) := by
  have h := degLT_pmul (xa m y) (xa_deg y) (xa m x) (xa_deg x)
  rw [← idx_top m] at h
  exact h

section core
variable (m : Nat) (p : Fin (2*m) → K) (hp0 : ∀ l, p l ≠ 0) (hpi : ∀ s t, p s = p t → s = t)

include hp0 hpi in
theorem main_low (x y : Fin (m+3+2) → K) (kk : Fin (m+3+2)) (hk : kk.val < m+3) :
    bil (jT K (m+3)) x y kk = Gpts m p x y kk + G10 m p x y kk := by
  rw [jlow m x y kk hk, hermite_interp p hp0 hpi _ (xa_pdeg m x y) kk.val, xa_c0, xa_c1, coef_top]
  rw [sum_congr (fun l => congrArg (· * coef (hLp p l) kk.val) (ps_pmul (xa m x) (xa m y) (p l)))]
  have hGp : Gpts m p x y kk = ∑ l, ps (xa m x) (p l) * ps (xa m y) (p l) * coef (hLp p l) kk.val :=
    sum_congr (fun l => by rw [dot_fpt, dot_fpt, wv_low m _ 0 0 kk hk])
  have hG1 : G10 m p x y kk = ∑ t, LocalAlgebraRank.Foundations.dot (u10 m t) x * LocalAlgebraRank.Foundations.dot (v10 m t) y * low10 m p t kk.val :=
    sum_congr (fun t => by rw [wv_low m _ _ _ kk hk])
  rw [hGp, hG1, g10_expand]
  exact low_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

include hp0 hpi in
theorem main_id (x y : Fin (m+3+2) → K) (kk : Fin (m+3+2)) :
    bil (jT K (m+3)) x y kk = Gpts m p x y kk + G10 m p x y kk := by
  cases Nat.lt_or_ge kk.val (m+3) with
  | inl hk => exact main_low m p hp0 hpi x y kk hk
  | inr hk =>
    cases Nat.lt_or_ge kk.val (m+4) with
    | inl hk4 =>
      have e : kk = jxE m := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hk4) hk)
      subst e
      unfold Gpts G10
      rw [sum_congr (fun l => by rw [wv_E m _ 0 0, rmul_zero]), sum_eq_zero (fun _ => rfl)]
      rw [sum_congr (fun t => by rw [wv_E m _ _ _]), g10_expand, jeps]
      exact eps_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | inr hk4 =>
      have e : kk = jxF m := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ kk.isLt) hk4)
      subst e
      have h2 : (jx2 m).val < m+3 := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))
      have hw2 : ∀ (low : Nat → K) (e0 ex : K), wv m low e0 ex (jx2 m) = low 2 :=
        fun low e0 ex => wv_low m low e0 ex (jx2 m) h2
      have hP : Gpts m p x y (jxF m) = Gpts m p x y (jx2 m) := by
        unfold Gpts
        refine sum_congr (fun l => ?_)
        rw [wv_F, hw2, radd_zero]
      have hG : G10 m p x y (jxF m)
          = G10 m p x y (jx2 m) + ∑ t, LocalAlgebraRank.Foundations.dot (u10 m t) x * LocalAlgebraRank.Foundations.dot (v10 m t) y * ex10 t := by
        unfold G10
        rw [← sum_add]
        refine sum_congr (fun t => ?_)
        rw [wv_F, hw2]
        ring
      rw [hP, hG, ← CRing.add_assoc, ← main_low m p hp0 hpi x y (jx2 m) h2, jlow2, jxeps, g10_expand]
      exact xeps_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _

include hp0 hpi in

theorem j2_upper_core : LocalAlgebraRank.Foundations.BilinRankLE (bil (jT K (m+3))) (2 * m + 10) :=
  rank_add
    (f := fun x y k => ∑ l, LocalAlgebraRank.Foundations.dot (fpt m (p l)) x * LocalAlgebraRank.Foundations.dot (fpt m (p l)) y
      * wv m (fun j => coef (hLp p l) j) 0 0 k)
    (g := fun x y k => ∑ t, LocalAlgebraRank.Foundations.dot (u10 m t) x * LocalAlgebraRank.Foundations.dot (v10 m t) y * wv m (low10 m p t) (e010 t) (ex10 t) k)
    ⟨fun l => fpt m (p l), fun l => fpt m (p l), fun l => wv m (fun j => coef (hLp p l) j) 0 0,
      fun _ _ _ => rfl⟩
    ⟨u10 m, v10 m, fun t => wv m (low10 m p t) (e010 t) (ex10 t), fun _ _ _ => rfl⟩
    (fun x y k => main_id m p hp0 hpi x y k)

end core

theorem zero_or_none : ∀ {n : Nat} (f : Fin n → K), (∃ i, f i = 0) ∨ (∀ i, f i ≠ 0)
  | 0, _ => Or.inr (fun i => i.elim0)
  | _+1, f => by
    cases fzero_em (f fz) with
    | inl h => exact Or.inl ⟨fz, h⟩
    | inr h =>
      cases zero_or_none (fun i => f i.succ) with
      | inl h' => obtain ⟨i, hi⟩ := h'; exact Or.inl ⟨i.succ, hi⟩
      | inr h' =>
        refine Or.inr (fun i => ?_)
        match i with
        | ⟨0, _⟩ => exact h
        | ⟨k+1, hk⟩ => exact h' ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem pick_points {n : Nat} (q : Fin (n+1) → K) (hq : ∀ i j, q i = q j → i = j) :
    ∃ p : Fin n → K, (∀ l, p l ≠ 0) ∧ (∀ s t, p s = p t → s = t) := by
  cases zero_or_none q with
  | inl h =>
    obtain ⟨i0, hi0⟩ := h
    refine ⟨fun j => q (skip i0 j), fun l hl => skip_ne i0 l (hq _ _ (hl.trans hi0.symm)),
      fun s t hst => skip_inj i0 (hq _ _ hst)⟩
  | inr h =>
    exact ⟨fun j => q (skip fz j), fun l => h _, fun s t hst => skip_inj fz (hq _ _ hst)⟩

theorem j2_upper : ∀ {s : Nat}, 3 ≤ s → ∀ (q : Fin (2*s-5) → K), (∀ i j, q i = q j → i = j) →
    BilinRankLE (mulJ K s) (2*(s+2))
  | 0, h, _, _ => absurd h (by decide)
  | 1, h, _, _ => absurd h (by decide)
  | 2, h, _, _ => absurd h (by decide)
  | m+3, _, q, hq => by
    obtain ⟨p, hp0, hpi⟩ := pick_points (n := 2*m) q hq
    exact (rankJ_iff (m+3) _).2 (j2_upper_core m p hp0 hpi)

theorem j2_upper_s3 : BilinRankLE (mulJ K 3) 10 :=
  (rankJ_iff 3 10).2 (j2_upper_core 0 (fun l => l.elim0) (fun l => l.elim0) (fun s _ _ => s.elim0))

end
end LocalAlgebraRank.Js2
