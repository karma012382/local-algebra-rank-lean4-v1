import LocalAlgebraRank.J4k.Defs
import LocalAlgebraRank.Js2.Table

/-!
# `LocalAlgebraRank.Jsk.Table`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.Jsk
open LocalAlgebraRank.Foundations LocalAlgebraRank.Js2 LocalAlgebraRank.J4k

def mulMK (s k : Nat) : Bool × Nat → Bool × Nat → Option (Bool × Nat)
  | (true, _), (true, _) => none
  | (true, d1), (false, d2) => if d1 + d2 < k then some (true, d1 + d2) else none
  | (false, d1), (true, d2) => if d1 + d2 < k then some (true, d1 + d2) else none
  | (false, d1), (false, d2) => if d1 + d2 < s then some (false, d1 + d2) else none

def liveK (s k : Nat) : Bool × Nat → Prop
  | (true, d) => d < k
  | (false, d) => d < s

theorem monoK_idx (s k : Nat) : ∀ m : Bool × Nat, liveK s k m → mono s (idx s m) = m
  | (true, d), _ => by
    show (if s ≤ s + d then (true, s + d - s) else (false, s + d)) = (true, d)
    rw [ite_eq_left (nle_add_r s d), nadd_sub_cancel_left]
  | (false, d), h => by
    show (if s ≤ d then (true, d - s) else (false, d)) = (false, d)
    rw [ite_eq_right (nnot_le_of_lt h)]

theorem mulMK_live (s k : Nat) : ∀ (m1 m2 m : Bool × Nat), mulMK s k m1 m2 = some m → liveK s k m
  | (true, _), (true, _), _, h => (none_ne_some h).elim
  | (true, d1), (false, d2), m, h => by
    show liveK s k m
    have h' : (if d1 + d2 < k then some (true, d1 + d2) else none) = some m := h
    by_cases e : d1 + d2 < k
    · rw [ite_eq_left e] at h'; cases h'; exact e
    · rw [ite_eq_right e] at h'; exact (none_ne_some h').elim
  | (false, d1), (true, d2), m, h => by
    have h' : (if d1 + d2 < k then some (true, d1 + d2) else none) = some m := h
    by_cases e : d1 + d2 < k
    · rw [ite_eq_left e] at h'; cases h'; exact e
    · rw [ite_eq_right e] at h'; exact (none_ne_some h').elim
  | (false, d1), (false, d2), m, h => by
    have h' : (if d1 + d2 < s then some (false, d1 + d2) else none) = some m := h
    by_cases e : d1 + d2 < s
    · rw [ite_eq_left e] at h'; cases h'; exact e
    · rw [ite_eq_right e] at h'; exact (none_ne_some h').elim

theorem jprodK_mono (s k i j : Nat) : jprodK s k i j = (mulMK s k (mono s i) (mono s j)).map (idx s) := by
  unfold jprodK mono
  by_cases hi : s ≤ i
  · rw [ite_eq_left hi, ite_eq_left hi]
    by_cases hj : s ≤ j
    · rw [ite_eq_left hj, ite_eq_left hj]; rfl
    · rw [ite_eq_right hj, ite_eq_right hj]
      show _ = Option.map (idx s) (if i - s + j < k then some (true, i - s + j) else none)
      by_cases e : i - s + j < k
      · rw [ite_eq_left e, ite_eq_left e]; rfl
      · rw [ite_eq_right e, ite_eq_right e]; rfl
  · rw [ite_eq_right hi, ite_eq_right hi]
    by_cases hj : s ≤ j
    · rw [ite_eq_left hj, ite_eq_left hj]
      show _ = Option.map (idx s) (if i + (j - s) < k then some (true, i + (j - s)) else none)
      by_cases e : i + (j - s) < k
      · rw [ite_eq_left e, ite_eq_left e]; rfl
      · rw [ite_eq_right e, ite_eq_right e]; rfl
    · rw [ite_eq_right hj, ite_eq_right hj]
      show _ = Option.map (idx s) (if i + j < s then some (false, i + j) else none)
      by_cases e : i + j < s
      · rw [ite_eq_left e, ite_eq_left e]; rfl
      · rw [ite_eq_right e, ite_eq_right e]; rfl

theorem mulMK_comm (s k : Nat) : ∀ m1 m2 : Bool × Nat, mulMK s k m1 m2 = mulMK s k m2 m1
  | (true, _), (true, _) => rfl
  | (true, d1), (false, d2) => by
    show (if d1 + d2 < k then some (true, d1 + d2) else none) = (if d2 + d1 < k then some (true, d2 + d1) else none)
    rw [Nat.add_comm d1 d2]
  | (false, d1), (true, d2) => by
    show (if d1 + d2 < k then some (true, d1 + d2) else none) = (if d2 + d1 < k then some (true, d2 + d1) else none)
    rw [Nat.add_comm d1 d2]
  | (false, d1), (false, d2) => by
    show (if d1 + d2 < s then some (false, d1 + d2) else none) = (if d2 + d1 < s then some (false, d2 + d1) else none)
    rw [Nat.add_comm d1 d2]

theorem jprodK_comm (s k i j : Nat) : jprodK s k i j = jprodK s k j i := by
  rw [jprodK_mono, jprodK_mono, mulMK_comm]

theorem jprodK_zero_left {s k j : Nat} (hs : 1 ≤ s) (hj : j < s + k) : jprodK s k 0 j = some j := by
  unfold jprodK
  rw [ite_eq_right (nnot_le_of_lt hs)]
  by_cases h : s ≤ j
  · rw [ite_eq_left h]
    obtain ⟨c, rfl⟩ := Nat.le.dest h
    rw [nadd_sub_cancel_left, Nat.zero_add]
    have hc : c < k := Nat.lt_of_add_lt_add_left hj
    rw [ite_eq_left hc]
  · rw [ite_eq_right h, Nat.zero_add]
    have hj' : j < s := Nat.lt_of_not_le h
    rw [ite_eq_left hj']

theorem idxK_lt (s k : Nat) : ∀ m : Bool × Nat, liveK s k m → idx s m < s + k
  | (true, _), h => Nat.add_lt_add_left h s
  | (false, _), h => Nat.lt_of_lt_of_le h (nle_add_r s k)

theorem jprodK_lt {s k i j l : Nat} (h : jprodK s k i j = some l) : l < s + k := by
  rw [jprodK_mono] at h
  cases e : mulMK s k (mono s i) (mono s j) with
  | none => rw [e] at h; exact (none_ne_some h).elim
  | some m =>
    rw [e] at h
    have h1 : some (idx s m) = some l := h
    cases h1
    exact idxK_lt s k m (mulMK_live s k _ _ m e)

def mul3K (s k : Nat) : Bool × Nat → Bool × Nat → Bool × Nat → Option (Bool × Nat)
  | (true, _), (true, _), _ => none
  | (true, _), _, (true, _) => none
  | _, (true, _), (true, _) => none
  | (true, d1), (false, d2), (false, d3) => if d1 + d2 + d3 < k then some (true, d1 + d2 + d3) else none
  | (false, d1), (true, d2), (false, d3) => if d1 + d2 + d3 < k then some (true, d1 + d2 + d3) else none
  | (false, d1), (false, d2), (true, d3) => if d1 + d2 + d3 < k then some (true, d1 + d2 + d3) else none
  | (false, d1), (false, d2), (false, d3) => if d1 + d2 + d3 < s then some (false, d1 + d2 + d3) else none

theorem ltk_le_s {s k d : Nat} (hs : k ≤ s) (h : d < k) : d < s := Nat.lt_of_lt_of_le h hs

theorem mul3K_left (s k : Nat) (hs : k ≤ s) :
    ∀ m1 m2 m3 : Bool × Nat, Option.bind (mulMK s k m1 m2) (fun m => mulMK s k m m3) = mul3K s k m1 m2 m3
  | (true, _), (true, _), (true, _) => rfl
  | (true, _), (true, _), (false, _) => rfl
  | (true, d1), (false, d2), (true, d3) => by
    show Option.bind (if d1 + d2 < k then some (true, d1 + d2) else none) _ = none
    rw [ite_some_bind]; by_cases h : d1 + d2 < k
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]
  | (false, d1), (true, d2), (true, d3) => by
    show Option.bind (if d1 + d2 < k then some (true, d1 + d2) else none) _ = none
    rw [ite_some_bind]; by_cases h : d1 + d2 < k
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]
  | (true, d1), (false, d2), (false, d3) => by
    show Option.bind (if d1 + d2 < k then some (true, d1 + d2) else none) _ =
      (if d1 + d2 + d3 < k then some (true, d1 + d2 + d3) else none)
    rw [ite_some_bind]; by_cases h : d1 + d2 < k
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Nat.lt_of_le_of_lt (nle_add_r _ d3) h'))]
  | (false, d1), (true, d2), (false, d3) => by
    show Option.bind (if d1 + d2 < k then some (true, d1 + d2) else none) _ =
      (if d1 + d2 + d3 < k then some (true, d1 + d2 + d3) else none)
    rw [ite_some_bind]; by_cases h : d1 + d2 < k
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Nat.lt_of_le_of_lt (nle_add_r _ d3) h'))]
  | (false, d1), (false, d2), (true, d3) => by
    show Option.bind (if d1 + d2 < s then some (false, d1 + d2) else none) _ =
      (if d1 + d2 + d3 < k then some (true, d1 + d2 + d3) else none)
    rw [ite_some_bind]; by_cases h : d1 + d2 < s
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (ltk_le_s hs (Nat.lt_of_le_of_lt (nle_add_r _ d3) h')))]
  | (false, d1), (false, d2), (false, d3) => by
    show Option.bind (if d1 + d2 < s then some (false, d1 + d2) else none) _ =
      (if d1 + d2 + d3 < s then some (false, d1 + d2 + d3) else none)
    rw [ite_some_bind]; by_cases h : d1 + d2 < s
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Nat.lt_of_le_of_lt (nle_add_r _ d3) h'))]

theorem mul3K_right (s k : Nat) (hs : k ≤ s) :
    ∀ m1 m2 m3 : Bool × Nat, Option.bind (mulMK s k m2 m3) (fun m => mulMK s k m1 m) = mul3K s k m1 m2 m3
  | (true, _), (true, _), (true, _) => rfl
  | (false, _), (true, _), (true, _) => rfl
  | (true, d1), (true, d2), (false, d3) => by
    show Option.bind (if d2 + d3 < k then some (true, d2 + d3) else none) _ = none
    rw [ite_some_bind]; by_cases h : d2 + d3 < k
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]
  | (true, d1), (false, d2), (true, d3) => by
    show Option.bind (if d2 + d3 < k then some (true, d2 + d3) else none) _ = none
    rw [ite_some_bind]; by_cases h : d2 + d3 < k
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]
  | (true, d1), (false, d2), (false, d3) => by
    show Option.bind (if d2 + d3 < s then some (false, d2 + d3) else none) _ =
      (if d1 + d2 + d3 < k then some (true, d1 + d2 + d3) else none)
    rw [ite_some_bind]; by_cases h : d2 + d3 < s
    · rw [ite_eq_left h]
      show (if d1 + (d2 + d3) < k then some (true, d1 + (d2 + d3)) else none) = _
      rw [nadd3]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (ltk_le_s hs (Nat.lt_of_le_of_lt (nle_add_l d1 _) (by rw [nadd3]; exact h'))))]
  | (false, d1), (true, d2), (false, d3) => by
    show Option.bind (if d2 + d3 < k then some (true, d2 + d3) else none) _ =
      (if d1 + d2 + d3 < k then some (true, d1 + d2 + d3) else none)
    rw [ite_some_bind]; by_cases h : d2 + d3 < k
    · rw [ite_eq_left h]
      show (if d1 + (d2 + d3) < k then some (true, d1 + (d2 + d3)) else none) = _
      rw [nadd3]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Nat.lt_of_le_of_lt (nle_add_l d1 _) (by rw [nadd3]; exact h')))]
  | (false, d1), (false, d2), (true, d3) => by
    show Option.bind (if d2 + d3 < k then some (true, d2 + d3) else none) _ =
      (if d1 + d2 + d3 < k then some (true, d1 + d2 + d3) else none)
    rw [ite_some_bind]; by_cases h : d2 + d3 < k
    · rw [ite_eq_left h]
      show (if d1 + (d2 + d3) < k then some (true, d1 + (d2 + d3)) else none) = _
      rw [nadd3]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Nat.lt_of_le_of_lt (nle_add_l d1 _) (by rw [nadd3]; exact h')))]
  | (false, d1), (false, d2), (false, d3) => by
    show Option.bind (if d2 + d3 < s then some (false, d2 + d3) else none) _ =
      (if d1 + d2 + d3 < s then some (false, d1 + d2 + d3) else none)
    rw [ite_some_bind]; by_cases h : d2 + d3 < s
    · rw [ite_eq_left h]
      show (if d1 + (d2 + d3) < s then some (false, d1 + (d2 + d3)) else none) = _
      rw [nadd3]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Nat.lt_of_le_of_lt (nle_add_l d1 _) (by rw [nadd3]; exact h')))]

theorem mulMK_assoc (s k : Nat) (hs : k ≤ s) (m1 m2 m3 : Bool × Nat) :
    Option.bind (mulMK s k m1 m2) (fun m => mulMK s k m m3) = Option.bind (mulMK s k m2 m3) (fun m => mulMK s k m1 m) := by
  rw [mul3K_left s k hs, mul3K_right s k hs]

theorem jprodK_assoc {s k : Nat} (hs : k ≤ s) (i j t : Nat) :
    Option.bind (jprodK s k i j) (fun a => jprodK s k a t) = Option.bind (jprodK s k j t) (fun b => jprodK s k i b) := by
  rw [jprodK_mono s k i j, jprodK_mono s k j t, bind_map_idx, bind_map_idx]
  have eL : Option.bind (mulMK s k (mono s i) (mono s j)) (fun m => jprodK s k (idx s m) t)
      = (Option.bind (mulMK s k (mono s i) (mono s j)) (fun m => mulMK s k m (mono s t))).map (idx s) := by
    cases e : mulMK s k (mono s i) (mono s j) with
    | none => rfl
    | some m =>
      show jprodK s k (idx s m) t = (mulMK s k m (mono s t)).map (idx s)
      rw [jprodK_mono, monoK_idx s k m (mulMK_live s k _ _ m e)]
  have eR : Option.bind (mulMK s k (mono s j) (mono s t)) (fun m => jprodK s k i (idx s m))
      = (Option.bind (mulMK s k (mono s j) (mono s t)) (fun m => mulMK s k (mono s i) m)).map (idx s) := by
    cases e : mulMK s k (mono s j) (mono s t) with
    | none => rfl
    | some m =>
      show jprodK s k i (idx s m) = (mulMK s k (mono s i) m).map (idx s)
      rw [jprodK_mono, monoK_idx s k m (mulMK_live s k _ _ m e)]
  rw [eL, eR, mulMK_assoc s k hs]

end LocalAlgebraRank.Jsk
