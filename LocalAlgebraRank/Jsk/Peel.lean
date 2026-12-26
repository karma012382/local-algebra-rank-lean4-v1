import LocalAlgebraRank.Jsk.Alg

/-!
# `LocalAlgebraRank.Jsk.Peel`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.Jsk
open LocalAlgebraRank.Foundations LocalAlgebraRank.NilPeel LocalAlgebraRank.Js2 LocalAlgebraRank.J4k

theorem le_sub_of_add_le' {a d r : Nat} (h : a + d ≤ r) : a ≤ r - d := by
  obtain ⟨c, hc⟩ := Nat.le.dest h
  rw [← hc, Nat.add_right_comm a d c, nadd_sub_cancel]
  exact nle_add_r a c

theorem le_of_add_le_right' {a d r : Nat} (h : a + d ≤ r) : d ≤ r :=
  Nat.le_trans (nle_add_l a d) h

section
variable {K : Type} [Field' K]

def peelC {n : Nat} (c : Fin (n+1)) : Fin n → Fin (n+1) → K := fun d => ev (skip c d)

theorem mv_peelC {n : Nat} (c : Fin (n+1)) (x : Fin (n+1) → K) (d : Fin n) :
    mv (peelC c) x d = x (skip c d) :=
  dot_ev_left x _

theorem peelC_hom {n : Nat} (c : Fin (n+1)) (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → K)
    (T' : Fin n → Fin n → Fin n → K)
    (hsk : ∀ a b d : Fin n, T (skip c a) (skip c b) (skip c d) = T' a b d)
    (htl : ∀ (j : Fin (n+1)) (d : Fin n), T c j (skip c d) = 0)
    (htr : ∀ (j : Fin (n+1)) (d : Fin n), T j c (skip c d) = 0) :
    MulHom T T' (peelC c) := by
  intro x y i
  rw [mv_peelC]
  show ∑ p, ∑ q, x p * y q * T p q (skip c i)
    = ∑ a, ∑ b, mv (peelC c) x a * mv (peelC c) y b * T' a b i
  rw [sum_skip c]
  have h0 : ∑ q, x c * y q * T c q (skip c i) = 0 :=
    sum_eq_zero (fun q => by rw [htl, rmul_zero])
  rw [h0, CRing.zero_add]
  refine sum_congr (fun a => ?_)
  rw [sum_skip c, htr, rmul_zero, CRing.zero_add]
  refine sum_congr (fun b => ?_)
  rw [hsk, mv_peelC, mv_peelC]

theorem peelC_onto {n : Nat} (c : Fin (n+1)) : Onto (peelC (K := K) c) := by
  intro z
  refine ⟨fun l => ∑ d, z d * ev (skip c d) l, fun i => ?_⟩
  rw [mv_peelC]
  refine (sum_single i _ (fun d hd => ?_)).trans ?_
  · rw [show ev (skip c d) (skip c i) = (0 : K) from
      ite_eq_right (fun e => hd (skip_inj _ e).symm), rmul_zero]
  · rw [show ev (skip c i) (skip c i) = (1 : K) from ite_eq_left rfl, rmul_one]

theorem peelC_nil {n : Nat} (c : Fin (n+1)) (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → K) (e : Fin (n+1) → K)
    (he : UnitE T e) (htt : ∀ l, T c c l = 0) : NilKer T e (peelC c) := by
  intro x hx
  have hx0 : ∀ p, p ≠ c → x p = 0 := by
    intro p hp
    obtain ⟨d, rfl⟩ := skip_surj c p hp
    exact (mv_peelC c x d).symm.trans (hx d)
  refine ⟨2, fun l => ?_⟩
  show bil T x (bil T x e) l = 0
  rw [bil_ext T (fun _ => rfl) (fun q => he.2 x q) l]
  show ∑ p, ∑ q, x p * x q * T p q l = 0
  refine (sum_single c _ (fun p hp => sum_eq_zero (fun q => by
    rw [hx0 p hp, rzero_mul, rzero_mul]))).trans ?_
  refine (sum_single c _ (fun q hq => by rw [hx0 q hq, rmul_zero, rzero_mul])).trans ?_
  show x c * x c * T c c l = 0
  rw [htt l, rmul_zero]

theorem peel_at {n : Nat} (c : Fin (n+1)) (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → K)
    (T' : Fin n → Fin n → Fin n → K) (e : Fin (n+1) → K) (hA : Assoc T) (he : UnitE T e)
    (hsk : ∀ a b d : Fin n, T (skip c a) (skip c b) (skip c d) = T' a b d)
    (htl : ∀ (j : Fin (n+1)) (d : Fin n), T c j (skip c d) = 0)
    (htr : ∀ (j : Fin (n+1)) (d : Fin n), T j c (skip c d) = 0)
    (htt : ∀ l, T c c l = 0) {r : Nat} (hr : LocalAlgebraRank.Foundations.BilinRankLE (bil T) r) :
    ∃ r', LocalAlgebraRank.Foundations.BilinRankLE (bil T') r' ∧ r' + 2 ≤ r :=
  peel_nil (N := n+1) (d := 1) (m := n) rfl hA he (peelC c) (peelC_hom c T T' hsk htl htr)
    (peelC_onto c) (peelC_nil c T e he htt) hr

end

theorem mulMK_succ_k (s k : Nat) : ∀ m1 m2 : Bool × Nat,
    mulMK s (k+1) m1 m2 = mulMK s k m1 m2 ∨ (mulMK s k m1 m2 = none ∧ mulMK s (k+1) m1 m2 = some (true, k))
  | (true, _), (true, _) => Or.inl rfl
  | (true, d1), (false, d2) => by
    show (if d1 + d2 < k + 1 then some (true, d1 + d2) else none)
        = (if d1 + d2 < k then some (true, d1 + d2) else none) ∨
      ((if d1 + d2 < k then some (true, d1 + d2) else none) = none ∧
        (if d1 + d2 < k + 1 then some (true, d1 + d2) else none) = some (true, k))
    by_cases h : d1 + d2 < k
    · rw [ite_eq_left h, ite_eq_left (Nat.lt_succ_of_lt h)]; exact Or.inl rfl
    · by_cases h1 : d1 + d2 < k + 1
      · have he : d1 + d2 = k := Nat.le_antisymm (Nat.le_of_lt_succ h1) (Nat.le_of_not_lt h)
        rw [ite_eq_right h, ite_eq_left h1, he]; exact Or.inr ⟨rfl, rfl⟩
      · rw [ite_eq_right h, ite_eq_right h1]; exact Or.inl rfl
  | (false, d1), (true, d2) => by
    show (if d1 + d2 < k + 1 then some (true, d1 + d2) else none)
        = (if d1 + d2 < k then some (true, d1 + d2) else none) ∨
      ((if d1 + d2 < k then some (true, d1 + d2) else none) = none ∧
        (if d1 + d2 < k + 1 then some (true, d1 + d2) else none) = some (true, k))
    by_cases h : d1 + d2 < k
    · rw [ite_eq_left h, ite_eq_left (Nat.lt_succ_of_lt h)]; exact Or.inl rfl
    · by_cases h1 : d1 + d2 < k + 1
      · have he : d1 + d2 = k := Nat.le_antisymm (Nat.le_of_lt_succ h1) (Nat.le_of_not_lt h)
        rw [ite_eq_right h, ite_eq_left h1, he]; exact Or.inr ⟨rfl, rfl⟩
      · rw [ite_eq_right h, ite_eq_right h1]; exact Or.inl rfl
  | (false, _), (false, _) => Or.inl rfl

theorem oc_peel_k (s k a b d : Nat) (hd : d < s + k) :
    oc (jprodK s (k+1) a b) d = oc (jprodK s k a b) d := by
  rw [jprodK_mono, jprodK_mono]
  cases mulMK_succ_k s k (mono s a) (mono s b) with
  | inl h => rw [h]
  | inr h =>
    rw [h.1, h.2]
    show Nat.beq (s + k) d = false
    exact nbeq_false (fun e => Nat.lt_irrefl (s + k) (Nat.lt_of_le_of_lt (Nat.le_of_eq e) hd))

theorem oc_top_k (s k j d : Nat) (hd : d < s + k) : oc (jprodK s (k+1) (s + k) j) d = false := by
  rw [jprodK_mono]
  have hm : mono s (s + k) = (true, k) := by
    show (if s ≤ s + k then (true, s + k - s) else (false, s + k)) = (true, k)
    rw [ite_eq_left (nle_add_r s k), nadd_sub_cancel_left]
  rw [hm]
  cases e : mono s j with
  | mk b d2 =>
    cases b with
    | true => rfl
    | false =>
      show oc (Option.map (idx s) (if k + d2 < k + 1 then some (true, k + d2) else none)) d = false
      by_cases h : k + d2 < k + 1
      · rw [ite_eq_left h]
        show Nat.beq (s + (k + d2)) d = false
        exact nbeq_false (fun e' => Nat.lt_irrefl d (Nat.lt_of_lt_of_le hd
          (by rw [← e']; exact Nat.add_le_add_left (nle_add_r k d2) s)))
      · rw [ite_eq_right h]; rfl

theorem jprodK_top_top_k (s k : Nat) : jprodK s (k+1) (s + k) (s + k) = none := by
  rw [jprodK_mono]
  have hm : mono s (s + k) = (true, k) := by
    show (if s ≤ s + k then (true, s + k - s) else (false, s + k)) = (true, k)
    rw [ite_eq_left (nle_add_r s k), nadd_sub_cancel_left]
  rw [hm]; rfl

section
variable {K : Type} [Field' K]

theorem skip_lastF_val {n : Nat} (j : Fin n) : (skip (lastF n) j).val = j.val := skip_last_val j

theorem peel_k_bil {s k : Nat} (hs : k + 1 ≤ s) {r : Nat}
    (hr : LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K s (k+1))) r) :
    ∃ r', LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K s k)) r' ∧ r' + 2 ≤ r := by
  have hs1 : 1 ≤ s := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k)) hs
  have h0 : 0 < s + k + 1 := Nat.zero_lt_succ _
  refine peel_at (n := s + k) (lastF (s + k)) (tv K s (k+1) (s+k+1)) (tv K s k (s+k)) (ev ⟨0, h0⟩)
    (tv_assoc hs rfl) (tv_unit hs1 rfl h0) (fun a b d => ?_) (fun j d => ?_) (fun j d => ?_) (fun l => ?_) hr
  · show ind (jprodK s (k+1) (skip (lastF (s+k)) a).val (skip (lastF (s+k)) b).val) (skip (lastF (s+k)) d).val
      = ind (jprodK s k a.val b.val) d.val
    rw [skip_lastF_val, skip_lastF_val, skip_lastF_val]
    show (if oc (jprodK s (k+1) a.val b.val) d.val = true then (1 : K) else 0)
      = if oc (jprodK s k a.val b.val) d.val = true then 1 else 0
    rw [oc_peel_k s k a.val b.val d.val d.isLt]
  · show (if oc (jprodK s (k+1) (s + k) j.val) (skip (lastF (s+k)) d).val = true then (1 : K) else 0) = 0
    rw [skip_lastF_val, oc_top_k s k j.val d.val d.isLt]
    exact ite_eq_right (fun e => Bool.noConfusion e)
  · show (if oc (jprodK s (k+1) j.val (s + k)) (skip (lastF (s+k)) d).val = true then (1 : K) else 0) = 0
    rw [skip_lastF_val, jprodK_comm, oc_top_k s k j.val d.val d.isLt]
    exact ite_eq_right (fun e => Bool.noConfusion e)
  · show ind (jprodK s (k+1) (s + k) (s + k)) l.val = (0 : K)
    rw [jprodK_top_top_k]; exact ind_none _

end

theorem idxK_sk (s k : Nat) : ∀ m : Bool × Nat, liveK s k m → idx (s+1) m = sk s (idx s m)
  | (true, d), _ => by
    show s + 1 + d = sk s (s + d)
    unfold sk
    rw [ite_eq_right (nnot_lt_of_le (nle_add_r s d)), nadd_right_comm']
  | (false, d), h => by
    show d = sk s d
    unfold sk
    rw [ite_eq_left (show d < s from h)]

theorem mulMK_succ_s (s k : Nat) : ∀ m1 m2 : Bool × Nat,
    mulMK (s+1) k m1 m2 = mulMK s k m1 m2 ∨ (mulMK s k m1 m2 = none ∧ mulMK (s+1) k m1 m2 = some (false, s))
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

theorem oc_peel_s (s k a b d : Nat) :
    oc (jprodK (s+1) k (sk s a) (sk s b)) (sk s d) = oc (jprodK s k a b) d := by
  have e1 : jprodK (s+1) k (sk s a) (sk s b) = (mulMK (s+1) k (mono s a) (mono s b)).map (idx (s+1)) := by
    rw [jprodK_mono, mono_sk, mono_sk]
  have e2 : jprodK s k a b = (mulMK s k (mono s a) (mono s b)).map (idx s) := jprodK_mono s k a b
  rw [e1, e2]
  cases mulMK_succ_s s k (mono s a) (mono s b) with
  | inl h =>
    rw [h]
    cases e : mulMK s k (mono s a) (mono s b) with
    | none => rfl
    | some m =>
      show Nat.beq (idx (s+1) m) (sk s d) = Nat.beq (idx s m) d
      rw [idxK_sk s k m (mulMK_live s k _ _ m e), beq_sk]
  | inr h =>
    rw [h.1, h.2]
    show Nat.beq s (sk s d) = false
    exact nbeq_false (fun e => sk_ne_s s d e.symm)

theorem jprodK_top_s (s k j : Nat) (hk : k ≤ s) :
    jprodK (s+1) k s j = none ∨ jprodK (s+1) k s j = some s := by
  rw [jprodK_mono]
  have hm : mono (s+1) s = (false, s) := ite_eq_right (nnot_le_of_lt (Nat.lt_succ_self s))
  rw [hm]
  cases mono (s+1) j with
  | mk b d =>
    cases b with
    | false =>
      show Option.map (idx (s+1)) (if s + d < s + 1 then some (false, s + d) else none) = none ∨
        Option.map (idx (s+1)) (if s + d < s + 1 then some (false, s + d) else none) = some s
      by_cases h : s + d < s + 1
      · have hd : d = 0 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_add_lt_add_left h)) (Nat.zero_le d)
        rw [ite_eq_left h, hd]; exact Or.inr rfl
      · rw [ite_eq_right h]; exact Or.inl rfl
    | true =>
      show Option.map (idx (s+1)) (if s + d < k then some (true, s + d) else none) = none ∨ _
      rw [ite_eq_right (nnot_lt_of_le (Nat.le_trans hk (nle_add_r s d)))]; exact Or.inl rfl

theorem oc_top_s (s k j d : Nat) (hk : k ≤ s) : oc (jprodK (s+1) k s j) (sk s d) = false := by
  cases jprodK_top_s s k j hk with
  | inl h => rw [h]; rfl
  | inr h =>
    rw [h]
    exact nbeq_false (fun e => sk_ne_s s d e.symm)

theorem jprodK_top_top_s (s k : Nat) (hs : 1 ≤ s) : jprodK (s+1) k s s = none := by
  rw [jprodK_mono]
  have hm : mono (s+1) s = (false, s) := ite_eq_right (nnot_le_of_lt (Nat.lt_succ_self s))
  rw [hm]
  show Option.map (idx (s+1)) (if s + s < s + 1 then some (false, s + s) else none) = none
  rw [ite_eq_right (nnot_lt_of_le (Nat.add_le_add_left hs s))]
  rfl

section
variable {K : Type} [Field' K]

def topS (s k : Nat) : Fin (s+k+1) := ⟨s, Nat.lt_succ_of_le (nle_add_r s k)⟩

theorem skip_topS_val (s k : Nat) (d : Fin (s+k)) : (skip (topS s k) d).val = sk s d.val := by
  unfold skip sk
  by_cases h : d.val < s
  · rw [ite_eq_left (show d.val < (topS s k).val from h), ite_eq_left h]
  · rw [ite_eq_right (show ¬ d.val < (topS s k).val from h), ite_eq_right h]; rfl

def castS (s k : Nat) (i : Fin (s+k+1)) : Fin (s+1+k) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq (nadd_right_comm' s k 1))⟩

theorem peel_s_bil {s k : Nat} (hk : k ≤ s) (hs : 1 ≤ s) {r : Nat}
    (hr : LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K (s+1) k)) r) :
    ∃ r', LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K s k)) r' ∧ r' + 2 ≤ r := by
  have h0 : 0 < s + k + 1 := Nat.zero_lt_succ _
  have hr' : LocalAlgebraRank.Foundations.BilinRankLE (bil (tv K (s+1) k (s+k+1))) r :=
    LocalAlgebraRank.ReindexKit.rank_reindex (castS s k) (castS s k) (castS s k) (fun _ _ _ => rfl) hr
  refine peel_at (n := s + k) (topS s k) (tv K (s+1) k (s+k+1)) (tv K s k (s+k)) (ev ⟨0, h0⟩)
    (tv_assoc (Nat.le_succ_of_le hk) (nadd_right_comm' s 1 k)) (tv_unit (Nat.succ_le_succ (Nat.zero_le s))
      (nadd_right_comm' s 1 k) h0) (fun a b d => ?_) (fun j d => ?_) (fun j d => ?_) (fun l => ?_) hr'
  · show ind (jprodK (s+1) k (skip (topS s k) a).val (skip (topS s k) b).val) (skip (topS s k) d).val
      = ind (jprodK s k a.val b.val) d.val
    rw [skip_topS_val, skip_topS_val, skip_topS_val]
    show (if oc (jprodK (s+1) k (sk s a.val) (sk s b.val)) (sk s d.val) = true then (1 : K) else 0)
      = if oc (jprodK s k a.val b.val) d.val = true then 1 else 0
    rw [oc_peel_s]
  · show (if oc (jprodK (s+1) k s j.val) (skip (topS s k) d).val = true then (1 : K) else 0) = 0
    rw [skip_topS_val, oc_top_s s k j.val d.val hk]
    exact ite_eq_right (fun e => Bool.noConfusion e)
  · show (if oc (jprodK (s+1) k j.val s) (skip (topS s k) d).val = true then (1 : K) else 0) = 0
    rw [skip_topS_val, jprodK_comm, oc_top_s s k j.val d.val hk]
    exact ite_eq_right (fun e => Bool.noConfusion e)
  · show ind (jprodK (s+1) k s s) l.val = (0 : K)
    rw [jprodK_top_top_s s k hs]; exact ind_none _

theorem conv_peel {s k r : Nat}
    (h : ∃ r', LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K s k)) r' ∧ r' + 2 ≤ r) :
    2 ≤ r ∧ LocalAlgebraRank.Js2.BilinRankLE (mulJK K s k) (r - 2) := by
  obtain ⟨r', h1, h2⟩ := h
  exact ⟨le_of_add_le_right' h2, (rankK_iff s k (r - 2)).2 (rank_mono h1 (le_sub_of_add_le' h2))⟩

theorem j_peel_s {s k r : Nat} (hk : k ≤ s) (hs : 1 ≤ s) (h : LocalAlgebraRank.Js2.BilinRankLE (mulJK K (s+1) k) r) :
    2 ≤ r ∧ LocalAlgebraRank.Js2.BilinRankLE (mulJK K s k) (r - 2) :=
  conv_peel (peel_s_bil hk hs ((rankK_iff (s+1) k r).1 h))

theorem j_peel_k {s k r : Nat} (hs : k + 1 ≤ s) (h : LocalAlgebraRank.Js2.BilinRankLE (mulJK K s (k+1)) r) :
    2 ≤ r ∧ LocalAlgebraRank.Js2.BilinRankLE (mulJK K s k) (r - 2) :=
  conv_peel (peel_k_bil hs ((rankK_iff s (k+1) r).1 h))

end

end LocalAlgebraRank.Jsk
