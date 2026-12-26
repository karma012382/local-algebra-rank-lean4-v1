import LocalAlgebraRank.Js2.Defs
import LocalAlgebraRank.Foundations.Base

/-!
# `LocalAlgebraRank.Js2.Table`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.Js2
open LocalAlgebraRank.Foundations

theorem nlt_of_le_of_lt {a b c : Nat} (h1 : a ≤ b) (h2 : b < c) : a < c := Nat.lt_of_le_of_lt h1 h2

theorem nle_add_r (a b : Nat) : a ≤ a + b := Nat.le_add_right a b

theorem nle_add_l (a b : Nat) : b ≤ a + b := by rw [Nat.add_comm]; exact Nat.le_add_right b a

theorem nnot_lt_of_le {a b : Nat} (h : b ≤ a) : ¬ a < b := fun h' => Nat.lt_irrefl a (Nat.lt_of_lt_of_le h' h)

theorem nnot_le_of_lt {a b : Nat} (h : a < b) : ¬ b ≤ a := fun h' => Nat.lt_irrefl a (Nat.lt_of_lt_of_le h h')

def isS {α : Type} : Option α → Prop
  | none => False
  | some _ => True

theorem none_ne_some {α : Type} {a : α} (h : (none : Option α) = some a) : False :=
  Eq.mpr (congrArg isS h) trivial

def mulM (s : Nat) : Bool × Nat → Bool × Nat → Option (Bool × Nat)
  | (true, _), (true, _) => none
  | (true, d1), (false, d2) => if d1 + d2 < 2 then some (true, d1 + d2) else none
  | (false, d1), (true, d2) => if d1 + d2 < 2 then some (true, d1 + d2) else none
  | (false, d1), (false, d2) => if d1 + d2 < s then some (false, d1 + d2) else none

def mono (s i : Nat) : Bool × Nat := if s ≤ i then (true, i - s) else (false, i)

def idx (s : Nat) : Bool × Nat → Nat
  | (true, d) => s + d
  | (false, d) => d

def live (s : Nat) : Bool × Nat → Prop
  | (true, d) => d < 2
  | (false, d) => d < s

theorem mono_idx (s : Nat) : ∀ m : Bool × Nat, live s m → mono s (idx s m) = m
  | (true, d), _ => by
    show (if s ≤ s + d then (true, s + d - s) else (false, s + d)) = (true, d)
    rw [ite_eq_left (nle_add_r s d), nadd_sub_cancel_left]
  | (false, d), h => by
    show (if s ≤ d then (true, d - s) else (false, d)) = (false, d)
    rw [ite_eq_right (nnot_le_of_lt h)]

theorem mulM_live (s : Nat) : ∀ (m1 m2 m : Bool × Nat), mulM s m1 m2 = some m → live s m
  | (true, _), (true, _), _, h => (none_ne_some h).elim
  | (true, d1), (false, d2), m, h => by
    show live s m
    have h' : (if d1 + d2 < 2 then some (true, d1 + d2) else none) = some m := h
    by_cases e : d1 + d2 < 2
    · rw [ite_eq_left e] at h'; cases h'; exact e
    · rw [ite_eq_right e] at h'; exact (none_ne_some h').elim
  | (false, d1), (true, d2), m, h => by
    have h' : (if d1 + d2 < 2 then some (true, d1 + d2) else none) = some m := h
    by_cases e : d1 + d2 < 2
    · rw [ite_eq_left e] at h'; cases h'; exact e
    · rw [ite_eq_right e] at h'; exact (none_ne_some h').elim
  | (false, d1), (false, d2), m, h => by
    have h' : (if d1 + d2 < s then some (false, d1 + d2) else none) = some m := h
    by_cases e : d1 + d2 < s
    · rw [ite_eq_left e] at h'; cases h'; exact e
    · rw [ite_eq_right e] at h'; exact (none_ne_some h').elim

theorem jprod_mono (s i j : Nat) : jprod s i j = (mulM s (mono s i) (mono s j)).map (idx s) := by
  unfold jprod mono
  by_cases hi : s ≤ i
  · rw [ite_eq_left hi, ite_eq_left hi]
    by_cases hj : s ≤ j
    · rw [ite_eq_left hj, ite_eq_left hj]; rfl
    · rw [ite_eq_right hj, ite_eq_right hj]
      show _ = Option.map (idx s) (if i - s + j < 2 then some (true, i - s + j) else none)
      by_cases e : i - s + j < 2
      · rw [ite_eq_left e, ite_eq_left e]; rfl
      · rw [ite_eq_right e, ite_eq_right e]; rfl
  · rw [ite_eq_right hi, ite_eq_right hi]
    by_cases hj : s ≤ j
    · rw [ite_eq_left hj, ite_eq_left hj]
      show _ = Option.map (idx s) (if i + (j - s) < 2 then some (true, i + (j - s)) else none)
      by_cases e : i + (j - s) < 2
      · rw [ite_eq_left e, ite_eq_left e]; rfl
      · rw [ite_eq_right e, ite_eq_right e]; rfl
    · rw [ite_eq_right hj, ite_eq_right hj]
      show _ = Option.map (idx s) (if i + j < s then some (false, i + j) else none)
      by_cases e : i + j < s
      · rw [ite_eq_left e, ite_eq_left e]; rfl
      · rw [ite_eq_right e, ite_eq_right e]; rfl

theorem mulM_comm (s : Nat) : ∀ m1 m2 : Bool × Nat, mulM s m1 m2 = mulM s m2 m1
  | (true, _), (true, _) => rfl
  | (true, d1), (false, d2) => by
    show (if d1 + d2 < 2 then some (true, d1 + d2) else none) = (if d2 + d1 < 2 then some (true, d2 + d1) else none)
    rw [Nat.add_comm d1 d2]
  | (false, d1), (true, d2) => by
    show (if d1 + d2 < 2 then some (true, d1 + d2) else none) = (if d2 + d1 < 2 then some (true, d2 + d1) else none)
    rw [Nat.add_comm d1 d2]
  | (false, d1), (false, d2) => by
    show (if d1 + d2 < s then some (false, d1 + d2) else none) = (if d2 + d1 < s then some (false, d2 + d1) else none)
    rw [Nat.add_comm d1 d2]

theorem jprod_comm (s i j : Nat) : jprod s i j = jprod s j i := by
  rw [jprod_mono, jprod_mono, mulM_comm]

theorem jprod_zero_left {s j : Nat} (hs : 1 ≤ s) (hj : j < s + 2) : jprod s 0 j = some j := by
  unfold jprod
  rw [ite_eq_right (nnot_le_of_lt hs)]
  by_cases h : s ≤ j
  · rw [ite_eq_left h]
    obtain ⟨c, rfl⟩ := Nat.le.dest h
    rw [nadd_sub_cancel_left, Nat.zero_add]
    have hc : c < 2 := Nat.lt_of_add_lt_add_left hj
    rw [ite_eq_left hc]
  · rw [ite_eq_right h, Nat.zero_add]
    have hj' : j < s := Nat.lt_of_not_le h
    rw [ite_eq_left hj']

theorem idx_lt (s : Nat) : ∀ m : Bool × Nat, live s m → idx s m < s + 2
  | (true, _), h => Nat.add_lt_add_left h s
  | (false, _), h => Nat.lt_of_lt_of_le h (nle_add_r s 2)

theorem jprod_lt {s i j l : Nat} (h : jprod s i j = some l) : l < s + 2 := by
  rw [jprod_mono] at h
  cases e : mulM s (mono s i) (mono s j) with
  | none => rw [e] at h; exact (none_ne_some h).elim
  | some m =>
    rw [e] at h
    have h1 : some (idx s m) = some l := h
    cases h1
    exact idx_lt s m (mulM_live s _ _ m e)

def mul3 (s : Nat) : Bool × Nat → Bool × Nat → Bool × Nat → Option (Bool × Nat)
  | (true, _), (true, _), _ => none
  | (true, _), _, (true, _) => none
  | _, (true, _), (true, _) => none
  | (true, d1), (false, d2), (false, d3) => if d1 + d2 + d3 < 2 then some (true, d1 + d2 + d3) else none
  | (false, d1), (true, d2), (false, d3) => if d1 + d2 + d3 < 2 then some (true, d1 + d2 + d3) else none
  | (false, d1), (false, d2), (true, d3) => if d1 + d2 + d3 < 2 then some (true, d1 + d2 + d3) else none
  | (false, d1), (false, d2), (false, d3) => if d1 + d2 + d3 < s then some (false, d1 + d2 + d3) else none

theorem ite_some_bind {α β : Type} (c : Prop) [Decidable c] (a : α) (f : α → Option β) :
    Option.bind (if c then some a else none) f = if c then f a else none := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem lt2_le_s {s d : Nat} (hs : 2 ≤ s) (h : d < 2) : d < s := Nat.lt_of_lt_of_le h hs

theorem mul3_left (s : Nat) (hs : 2 ≤ s) :
    ∀ m1 m2 m3 : Bool × Nat, Option.bind (mulM s m1 m2) (fun m => mulM s m m3) = mul3 s m1 m2 m3
  | (true, _), (true, _), (true, _) => rfl
  | (true, _), (true, _), (false, _) => rfl
  | (true, d1), (false, d2), (true, d3) => by
    show Option.bind (if d1 + d2 < 2 then some (true, d1 + d2) else none) _ = none
    rw [ite_some_bind]; by_cases h : d1 + d2 < 2
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]
  | (false, d1), (true, d2), (true, d3) => by
    show Option.bind (if d1 + d2 < 2 then some (true, d1 + d2) else none) _ = none
    rw [ite_some_bind]; by_cases h : d1 + d2 < 2
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]
  | (true, d1), (false, d2), (false, d3) => by
    show Option.bind (if d1 + d2 < 2 then some (true, d1 + d2) else none) _ =
      (if d1 + d2 + d3 < 2 then some (true, d1 + d2 + d3) else none)
    rw [ite_some_bind]; by_cases h : d1 + d2 < 2
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Nat.lt_of_le_of_lt (nle_add_r _ d3) h'))]
  | (false, d1), (true, d2), (false, d3) => by
    show Option.bind (if d1 + d2 < 2 then some (true, d1 + d2) else none) _ =
      (if d1 + d2 + d3 < 2 then some (true, d1 + d2 + d3) else none)
    rw [ite_some_bind]; by_cases h : d1 + d2 < 2
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Nat.lt_of_le_of_lt (nle_add_r _ d3) h'))]
  | (false, d1), (false, d2), (true, d3) => by
    show Option.bind (if d1 + d2 < s then some (false, d1 + d2) else none) _ =
      (if d1 + d2 + d3 < 2 then some (true, d1 + d2 + d3) else none)
    rw [ite_some_bind]; by_cases h : d1 + d2 < s
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (lt2_le_s hs (Nat.lt_of_le_of_lt (nle_add_r _ d3) h')))]
  | (false, d1), (false, d2), (false, d3) => by
    show Option.bind (if d1 + d2 < s then some (false, d1 + d2) else none) _ =
      (if d1 + d2 + d3 < s then some (false, d1 + d2 + d3) else none)
    rw [ite_some_bind]; by_cases h : d1 + d2 < s
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Nat.lt_of_le_of_lt (nle_add_r _ d3) h'))]

theorem nadd3 (a b c : Nat) : a + (b + c) = a + b + c := (Nat.add_assoc a b c).symm

theorem mul3_right (s : Nat) (hs : 2 ≤ s) :
    ∀ m1 m2 m3 : Bool × Nat, Option.bind (mulM s m2 m3) (fun m => mulM s m1 m) = mul3 s m1 m2 m3
  | (true, _), (true, _), (true, _) => rfl
  | (false, _), (true, _), (true, _) => rfl
  | (true, d1), (true, d2), (false, d3) => by
    show Option.bind (if d2 + d3 < 2 then some (true, d2 + d3) else none) _ = none
    rw [ite_some_bind]; by_cases h : d2 + d3 < 2
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]
  | (true, d1), (false, d2), (true, d3) => by
    show Option.bind (if d2 + d3 < 2 then some (true, d2 + d3) else none) _ = none
    rw [ite_some_bind]; by_cases h : d2 + d3 < 2
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]
  | (true, d1), (false, d2), (false, d3) => by
    show Option.bind (if d2 + d3 < s then some (false, d2 + d3) else none) _ =
      (if d1 + d2 + d3 < 2 then some (true, d1 + d2 + d3) else none)
    rw [ite_some_bind]; by_cases h : d2 + d3 < s
    · rw [ite_eq_left h]
      show (if d1 + (d2 + d3) < 2 then some (true, d1 + (d2 + d3)) else none) = _
      rw [nadd3]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (lt2_le_s hs (Nat.lt_of_le_of_lt (nle_add_l d1 _) (by rw [nadd3]; exact h'))))]
  | (false, d1), (true, d2), (false, d3) => by
    show Option.bind (if d2 + d3 < 2 then some (true, d2 + d3) else none) _ =
      (if d1 + d2 + d3 < 2 then some (true, d1 + d2 + d3) else none)
    rw [ite_some_bind]; by_cases h : d2 + d3 < 2
    · rw [ite_eq_left h]
      show (if d1 + (d2 + d3) < 2 then some (true, d1 + (d2 + d3)) else none) = _
      rw [nadd3]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Nat.lt_of_le_of_lt (nle_add_l d1 _) (by rw [nadd3]; exact h')))]
  | (false, d1), (false, d2), (true, d3) => by
    show Option.bind (if d2 + d3 < 2 then some (true, d2 + d3) else none) _ =
      (if d1 + d2 + d3 < 2 then some (true, d1 + d2 + d3) else none)
    rw [ite_some_bind]; by_cases h : d2 + d3 < 2
    · rw [ite_eq_left h]
      show (if d1 + (d2 + d3) < 2 then some (true, d1 + (d2 + d3)) else none) = _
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

theorem mulM_assoc (s : Nat) (hs : 2 ≤ s) (m1 m2 m3 : Bool × Nat) :
    Option.bind (mulM s m1 m2) (fun m => mulM s m m3) = Option.bind (mulM s m2 m3) (fun m => mulM s m1 m) := by
  rw [mul3_left s hs, mul3_right s hs]

theorem bind_map_idx (s : Nat) (o : Option (Bool × Nat)) (f : Nat → Option Nat) :
    Option.bind (o.map (idx s)) f = Option.bind o (fun m => f (idx s m)) := by
  cases o <;> rfl

theorem jprod_assoc {s : Nat} (hs : 2 ≤ s) (i j t : Nat) :
    Option.bind (jprod s i j) (fun a => jprod s a t) = Option.bind (jprod s j t) (fun b => jprod s i b) := by
  rw [jprod_mono s i j, jprod_mono s j t, bind_map_idx, bind_map_idx]
  have eL : Option.bind (mulM s (mono s i) (mono s j)) (fun m => jprod s (idx s m) t)
      = (Option.bind (mulM s (mono s i) (mono s j)) (fun m => mulM s m (mono s t))).map (idx s) := by
    cases e : mulM s (mono s i) (mono s j) with
    | none => rfl
    | some m =>
      show jprod s (idx s m) t = (mulM s m (mono s t)).map (idx s)
      rw [jprod_mono, mono_idx s m (mulM_live s _ _ m e)]
  have eR : Option.bind (mulM s (mono s j) (mono s t)) (fun m => jprod s i (idx s m))
      = (Option.bind (mulM s (mono s j) (mono s t)) (fun m => mulM s (mono s i) m)).map (idx s) := by
    cases e : mulM s (mono s j) (mono s t) with
    | none => rfl
    | some m =>
      show jprod s i (idx s m) = (mulM s (mono s i) m).map (idx s)
      rw [jprod_mono, mono_idx s m (mulM_live s _ _ m e)]
  rw [eL, eR, mulM_assoc s hs]

end LocalAlgebraRank.Js2
