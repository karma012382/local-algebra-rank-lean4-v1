import LocalAlgebraRank.Js2.Alg

/-!
# `LocalAlgebraRank.Js2.Peel`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.Js2
open LocalAlgebraRank.Foundations LocalAlgebraRank.NilPeel

def sk (s i : Nat) : Nat := if i < s then i else i + 1

theorem nadd_right_comm' (a b c : Nat) : a + b + c = a + c + b := by
  rw [Nat.add_assoc, Nat.add_comm b c, ← Nat.add_assoc]

theorem mono_sk (s i : Nat) : mono (s+1) (sk s i) = mono s i := by
  unfold sk mono
  by_cases h : i < s
  · rw [ite_eq_left h, ite_eq_right (nnot_le_of_lt (Nat.lt_succ_of_lt h)), ite_eq_right (nnot_le_of_lt h)]
  · rw [ite_eq_right h]
    have hs : s ≤ i := Nat.le_of_not_lt h
    obtain ⟨c, rfl⟩ := Nat.le.dest hs
    rw [ite_eq_left (Nat.succ_le_succ hs), ite_eq_left hs, nadd_sub_cancel_left,
      nadd_right_comm', nadd_sub_cancel_left]

theorem sk_ne_s (s k : Nat) : sk s k ≠ s := by
  unfold sk
  by_cases h : k < s
  · rw [ite_eq_left h]; exact Nat.ne_of_lt h
  · rw [ite_eq_right h]
    exact Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_of_not_lt h))

theorem sk_inj {s a b : Nat} (h : sk s a = sk s b) : a = b := by
  unfold sk at h
  by_cases ha : a < s
  · by_cases hb : b < s
    · rw [ite_eq_left ha, ite_eq_left hb] at h; exact h
    · rw [ite_eq_left ha, ite_eq_right hb] at h
      rw [h] at ha
      exact absurd (Nat.lt_trans (Nat.lt_succ_self b) ha) hb
  · by_cases hb : b < s
    · rw [ite_eq_right ha, ite_eq_left hb] at h
      rw [← h] at hb
      exact absurd (Nat.lt_trans (Nat.lt_succ_self a) hb) ha
    · rw [ite_eq_right ha, ite_eq_right hb] at h; exact Nat.succ.inj h

theorem beq_sk (s a b : Nat) : Nat.beq (sk s a) (sk s b) = Nat.beq a b := by
  cases e : Nat.beq a b with
  | true => rw [Nat.eq_of_beq_eq_true e]; exact nbeq_self _
  | false =>
    have hne : a ≠ b := fun h => by rw [h, nbeq_self] at e; exact Bool.noConfusion e
    exact nbeq_false (fun h => hne (sk_inj h))

theorem idx_sk (s : Nat) : ∀ m : Bool × Nat, live s m → idx (s+1) m = sk s (idx s m)
  | (true, d), _ => by
    show s + 1 + d = sk s (s + d)
    unfold sk
    rw [ite_eq_right (nnot_lt_of_le (nle_add_r s d)), nadd_right_comm']
  | (false, d), h => by
    show d = sk s d
    unfold sk
    rw [ite_eq_left (show d < s from h)]

theorem mulM_succ (s : Nat) : ∀ m1 m2 : Bool × Nat,
    mulM (s+1) m1 m2 = mulM s m1 m2 ∨ (mulM s m1 m2 = none ∧ mulM (s+1) m1 m2 = some (false, s))
  | (true, _), (true, _) => Or.inl rfl
  | (true, _), (false, _) => Or.inl rfl
  | (false, _), (true, _) => Or.inl rfl
  | (false, d1), (false, d2) => by
    show (if d1 + d2 < s + 1 then some (false, d1 + d2) else none)
        = (if d1 + d2 < s then some (false, d1 + d2) else none) ∨
      ((if d1 + d2 < s then some (false, d1 + d2) else none) = none ∧
        (if d1 + d2 < s + 1 then some (false, d1 + d2) else none) = some (false, s))
    by_cases h : d1 + d2 < s
    · rw [ite_eq_left h, ite_eq_left (Nat.lt_succ_of_lt h)]; exact Or.inl rfl
    · by_cases h1 : d1 + d2 < s + 1
      · have he : d1 + d2 = s := Nat.le_antisymm (Nat.le_of_lt_succ h1) (Nat.le_of_not_lt h)
        rw [ite_eq_right h, ite_eq_left h1, he]; exact Or.inr ⟨rfl, rfl⟩
      · rw [ite_eq_right h, ite_eq_right h1]; exact Or.inl rfl

theorem jcoef_sk (s a b k : Nat) : jcoef (s+1) (sk s a) (sk s b) (sk s k) = jcoef s a b k := by
  have e1 : jprod (s+1) (sk s a) (sk s b) = (mulM (s+1) (mono s a) (mono s b)).map (idx (s+1)) := by
    rw [jprod_mono, mono_sk, mono_sk]
  have e2 : jprod s a b = (mulM s (mono s a) (mono s b)).map (idx s) := jprod_mono s a b
  show oc (jprod (s+1) (sk s a) (sk s b)) (sk s k) = oc (jprod s a b) k
  rw [e1, e2]
  cases mulM_succ s (mono s a) (mono s b) with
  | inl h =>
    rw [h]
    cases e : mulM s (mono s a) (mono s b) with
    | none => rfl
    | some m =>
      show Nat.beq (idx (s+1) m) (sk s k) = Nat.beq (idx s m) k
      rw [idx_sk s m (mulM_live s _ _ m e), beq_sk]
  | inr h =>
    rw [h.1, h.2]
    show Nat.beq s (sk s k) = false
    exact nbeq_false (fun e => sk_ne_s s k e.symm)

theorem jprod_top (s j : Nat) (hs : 2 ≤ s) : jprod (s+1) s j = none ∨ jprod (s+1) s j = some s := by
  rw [jprod_mono]
  have hm : mono (s+1) s = (false, s) := ite_eq_right (nnot_le_of_lt (Nat.lt_succ_self s))
  rw [hm]
  cases mono (s+1) j with
  | mk e d =>
    cases e with
    | false =>
      show Option.map (idx (s+1)) (if s + d < s + 1 then some (false, s + d) else none) = none ∨
        Option.map (idx (s+1)) (if s + d < s + 1 then some (false, s + d) else none) = some s
      by_cases h : s + d < s + 1
      · have hd : d = 0 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_add_lt_add_left h)) (Nat.zero_le d)
        rw [ite_eq_left h, hd]; exact Or.inr rfl
      · rw [ite_eq_right h]; exact Or.inl rfl
    | true =>
      show Option.map (idx (s+1)) (if s + d < 2 then some (true, s + d) else none) = none ∨ _
      rw [ite_eq_right (nnot_lt_of_le (Nat.le_trans hs (nle_add_r s d)))]; exact Or.inl rfl

theorem jcoef_top_left (s j k : Nat) (hs : 2 ≤ s) : jcoef (s+1) s j (sk s k) = false := by
  show oc (jprod (s+1) s j) (sk s k) = false
  cases jprod_top s j hs with
  | inl h => rw [h]; rfl
  | inr h =>
    rw [h]
    exact nbeq_false (fun e => sk_ne_s s k e.symm)

theorem jcoef_top_right (s j k : Nat) (hs : 2 ≤ s) : jcoef (s+1) j s (sk s k) = false := by
  show oc (jprod (s+1) j s) (sk s k) = false
  rw [jprod_comm]
  exact jcoef_top_left s j k hs

theorem jprod_top_top (s : Nat) (hs : 1 ≤ s) : jprod (s+1) s s = none := by
  rw [jprod_mono]
  have hm : mono (s+1) s = (false, s) := ite_eq_right (nnot_le_of_lt (Nat.lt_succ_self s))
  rw [hm]
  show Option.map (idx (s+1)) (if s + s < s + 1 then some (false, s + s) else none) = none
  rw [ite_eq_right (nnot_lt_of_le (Nat.add_le_add_left hs s))]
  rfl

section
variable {K : Type} [Field' K]

def topIdx (s : Nat) : Fin (s+2+1) := ⟨s, Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (nle_add_r (s+1) 2)⟩

theorem skip_top_val (s : Nat) (k : Fin (s+2)) : (skip (topIdx s) k).val = sk s k.val := by
  unfold skip sk
  by_cases h : k.val < s
  · rw [ite_eq_left (show k.val < (topIdx s).val from h), ite_eq_left h]
  · rw [ite_eq_right (show ¬ k.val < (topIdx s).val from h), ite_eq_right h]; rfl

def peelP (s : Nat) : Fin (s+2) → Fin (s+2+1) → K := fun k => ev (skip (topIdx s) k)

theorem mv_peelP (s : Nat) (x : Fin (s+2+1) → K) (k : Fin (s+2)) : mv (peelP s) x k = x (skip (topIdx s) k) :=
  dot_ev_left x _

theorem jT_sk (s : Nat) (a b k : Fin (s+2)) :
    jT K (s+1) (skip (topIdx s) a) (skip (topIdx s) b) (skip (topIdx s) k) = jT K s a b k := by
  show (if jcoef (s+1) (skip (topIdx s) a).val (skip (topIdx s) b).val (skip (topIdx s) k).val = true
      then (1 : K) else 0) = if jcoef s a.val b.val k.val = true then 1 else 0
  rw [skip_top_val, skip_top_val, skip_top_val, jcoef_sk]

theorem jT_top_left (s : Nat) (hs : 2 ≤ s) (j : Fin (s+2+1)) (k : Fin (s+2)) :
    jT K (s+1) (topIdx s) j (skip (topIdx s) k) = 0 := by
  show (if jcoef (s+1) s j.val (skip (topIdx s) k).val = true then (1 : K) else 0) = 0
  rw [skip_top_val, jcoef_top_left s j.val k.val hs]
  exact ite_eq_right (fun e => Bool.noConfusion e)

theorem jT_top_right (s : Nat) (hs : 2 ≤ s) (j : Fin (s+2+1)) (k : Fin (s+2)) :
    jT K (s+1) j (topIdx s) (skip (topIdx s) k) = 0 := by
  show (if jcoef (s+1) j.val s (skip (topIdx s) k).val = true then (1 : K) else 0) = 0
  rw [skip_top_val, jcoef_top_right s j.val k.val hs]
  exact ite_eq_right (fun e => Bool.noConfusion e)

theorem peelP_hom (s : Nat) (hs : 2 ≤ s) : MulHom (jT K (s+1)) (jT K s) (peelP s) := by
  intro x y i
  rw [mv_peelP]
  show ∑ p, ∑ q, x p * y q * jT K (s+1) p q (skip (topIdx s) i)
    = ∑ a, ∑ b, mv (peelP s) x a * mv (peelP s) y b * jT K s a b i
  rw [sum_skip (topIdx s)]
  have h0 : ∑ q, x (topIdx s) * y q * jT K (s+1) (topIdx s) q (skip (topIdx s) i) = 0 :=
    sum_eq_zero (fun q => by rw [jT_top_left s hs, rmul_zero])
  rw [h0, CRing.zero_add]
  refine sum_congr (fun a => ?_)
  rw [sum_skip (topIdx s), jT_top_right s hs, rmul_zero, CRing.zero_add]
  refine sum_congr (fun b => ?_)
  rw [jT_sk, mv_peelP, mv_peelP]

theorem peelP_onto (s : Nat) : Onto (peelP (K := K) s) := by
  intro z
  refine ⟨fun l => ∑ k, z k * ev (skip (topIdx s) k) l, fun i => ?_⟩
  rw [mv_peelP]
  refine (sum_single i _ (fun k hk => ?_)).trans ?_
  · rw [show ev (skip (topIdx s) k) (skip (topIdx s) i) = (0 : K) from
      ite_eq_right (fun e => hk (skip_inj _ e).symm), rmul_zero]
  · rw [show ev (skip (topIdx s) i) (skip (topIdx s) i) = (1 : K) from ite_eq_left rfl, rmul_one]

theorem peelP_nil (s : Nat) (hs : 2 ≤ s) : NilKer (jT K (s+1)) (ev fz) (peelP s) := by
  intro x hx
  have hx0 : ∀ p, p ≠ topIdx s → x p = 0 := by
    intro p hp
    obtain ⟨k, rfl⟩ := skip_surj (topIdx s) p hp
    exact (mv_peelP s x k).symm.trans (hx k)
  refine ⟨2, fun l => ?_⟩
  have hu : UnitE (jT K (s+1)) (ev fz) := jT_unit (Nat.succ_pos s)
  show bil (jT K (s+1)) x (bil (jT K (s+1)) x (ev fz)) l = 0
  rw [bil_ext (jT K (s+1)) (fun _ => rfl) (fun q => hu.2 x q) l]
  show ∑ p, ∑ q, x p * x q * jT K (s+1) p q l = 0
  refine (sum_single (topIdx s) _ (fun p hp => sum_eq_zero (fun q => by
    rw [hx0 p hp, rzero_mul, rzero_mul]))).trans ?_
  refine (sum_single (topIdx s) _ (fun q hq => by rw [hx0 q hq, rmul_zero, rzero_mul])).trans ?_
  show x (topIdx s) * x (topIdx s) * (if jcoef (s+1) s s l.val = true then (1 : K) else 0) = 0
  have hc : jcoef (s+1) s s l.val = false := by
    show oc (jprod (s+1) s s) l.val = false
    rw [jprod_top_top s (Nat.le_trans (Nat.le_succ 1) hs)]
    rfl
  rw [hc, show (if false = true then (1 : K) else 0) = 0 from ite_eq_right (fun e => Bool.noConfusion e),
    rmul_zero]

theorem j2_step {s : Nat} (hs : 2 ≤ s) {r : Nat} (hr : LocalAlgebraRank.Foundations.BilinRankLE (bil (jT K (s+1))) r) :
    ∃ r', LocalAlgebraRank.Foundations.BilinRankLE (bil (jT K s)) r' ∧ r' + 2 ≤ r :=
  peel_nil (N := s+2+1) (d := 1) (m := s+2) rfl (jT_assoc (Nat.le_succ_of_le hs))
    (jT_unit (Nat.succ_pos s)) (peelP s) (peelP_hom s hs) (peelP_onto s) (peelP_nil s hs) hr

end

end LocalAlgebraRank.Js2
