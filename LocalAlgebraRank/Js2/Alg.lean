import LocalAlgebraRank.Js2.Bridge
import LocalAlgebraRank.Js2.Table

/-!
# `LocalAlgebraRank.Js2.Alg`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.Js2
open LocalAlgebraRank.Foundations LocalAlgebraRank.NilPeel

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [CRing F]

theorem sum4_reorder {a b c d : Nat} (G : Fin a → Fin b → Fin c → Fin d → F) :
    ∑ s, ∑ t, ∑ i, ∑ j, G s t i j = ∑ i, ∑ j, ∑ t, ∑ s, G s t i j :=
  calc ∑ s, ∑ t, ∑ i, ∑ j, G s t i j = ∑ s, ∑ i, ∑ j, ∑ t, G s t i j := sum_congr (fun s =>
        (sum_comm (fun t i => ∑ j, G s t i j)).trans (sum_congr (fun i => sum_comm (fun t j => G s t i j))))
    _ = ∑ i, ∑ s, ∑ j, ∑ t, G s t i j := sum_comm (fun s i => ∑ j, ∑ t, G s t i j)
    _ = ∑ i, ∑ j, ∑ t, ∑ s, G s t i j := sum_congr (fun i =>
        (sum_comm (fun s j => ∑ t, G s t i j)).trans (sum_congr (fun j => sum_comm (fun s t => G s t i j))))

theorem assoc_of_struct {n : Nat} {T : Fin n → Fin n → Fin n → F}
    (h : ∀ i j t l, ∑ s, T i j s * T s t l = ∑ s, T j t s * T i s l) : Assoc T := by
  intro x y z l
  have eL : bil T (bil T x y) z l = ∑ i, ∑ j, ∑ t, x i * y j * z t * ∑ s, T i j s * T s t l := by
    have hA : ∀ s t, bil T x y s * z t * T s t l
        = ∑ i, ∑ j, x i * y j * z t * (T i j s * T s t l) := by
      intro s t
      show (∑ i, ∑ j, x i * y j * T i j s) * z t * T s t l = _
      rw [CRing.mul_assoc, ← sum_mul_right]
      refine sum_congr (fun i => ?_)
      rw [← sum_mul_right]
      exact sum_congr (fun j => by ring)
    show ∑ s, ∑ t, bil T x y s * z t * T s t l = _
    rw [sum_congr (fun s => sum_congr (fun t => hA s t))]
    refine (sum4_reorder _).trans (sum_congr (fun i => sum_congr (fun j => sum_congr (fun t => ?_))))
    exact sum_mul_left _ _
  have eR : bil T x (bil T y z) l = ∑ i, ∑ j, ∑ t, x i * y j * z t * ∑ s, T j t s * T i s l := by
    have hB : ∀ i s, x i * bil T y z s * T i s l
        = ∑ j, ∑ t, x i * y j * z t * (T j t s * T i s l) := by
      intro i s
      show x i * (∑ j, ∑ t, y j * z t * T j t s) * T i s l = _
      have e0 : x i * (∑ j, ∑ t, y j * z t * T j t s) * T i s l
          = (∑ j, ∑ t, y j * z t * T j t s) * (x i * T i s l) := by ring
      rw [e0, ← sum_mul_right]
      refine sum_congr (fun j => ?_)
      rw [← sum_mul_right]
      exact sum_congr (fun t => by ring)
    show ∑ i, ∑ s, x i * bil T y z s * T i s l = _
    rw [sum_congr (fun i => sum_congr (fun s => hB i s))]
    refine sum_congr (fun i => ?_)
    refine (sum_comm _).trans (sum_congr (fun j => ?_))
    refine (sum_comm _).trans (sum_congr (fun t => ?_))
    exact sum_mul_left _ _
  rw [eL, eR]
  exact sum_congr (fun i => sum_congr (fun j => sum_congr (fun t => by rw [h i j t l])))

end

def oc (o : Option Nat) (k : Nat) : Bool :=
  match o with
  | some l => Nat.beq l k
  | none => false

theorem nbeq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n+1 => nbeq_self n

theorem nbeq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

section
variable {K : Type} [Field' K]

def ind (o : Option Nat) (k : Nat) : K := if oc o k = true then 1 else 0

theorem jT_ind (s : Nat) (i j k : Fin (s+2)) : jT K s i j k = ind (jprod s i.val j.val) k.val := rfl

theorem ind_none (k : Nat) : (ind none k : K) = 0 := ite_eq_right (fun h => Bool.noConfusion h)

theorem ind_some_self (k : Nat) : (ind (some k) k : K) = 1 := ite_eq_left (nbeq_self k)

theorem ind_some_ne {l k : Nat} (h : l ≠ k) : (ind (some l) k : K) = 0 := by
  show (if Nat.beq l k = true then (1 : K) else 0) = 0
  rw [nbeq_false h]
  exact ite_eq_right (fun e => Bool.noConfusion e)

theorem sum_ind {N : Nat} (o : Option Nat) (ho : ∀ m, o = some m → m < N) (f : Nat → Option Nat) (l : Nat) :
    sum (fun a : Fin N => (ind o a.val : K) * ind (f a.val) l) = ind (Option.bind o f) l := by
  cases o with
  | none =>
    refine (sum_eq_zero (fun a => ?_)).trans (ind_none l).symm
    rw [ind_none, rzero_mul]
  | some m =>
    have hm : m < N := ho m rfl
    refine (sum_single ⟨m, hm⟩ _ (fun a ha => ?_)).trans ?_
    · have hne : m ≠ a.val := fun e => ha (Fin.ext e.symm)
      rw [ind_some_ne hne, rzero_mul]
    · show (ind (some m) m : K) * ind (f m) l = ind (f m) l
      rw [ind_some_self, CRing.one_mul]

theorem jT_assoc {s : Nat} (hs : 2 ≤ s) : Assoc (jT K s) := by
  apply assoc_of_struct
  intro i j t l
  have e1 : ∑ a, jT K s i j a * jT K s a t l
      = ind (Option.bind (jprod s i.val j.val) (fun a => jprod s a t.val)) l.val :=
    sum_ind (jprod s i.val j.val) (fun m h => jprod_lt h) (fun a => jprod s a t.val) l.val
  have e2 : ∑ a, jT K s j t a * jT K s i a l
      = ind (Option.bind (jprod s j.val t.val) (fun b => jprod s i.val b)) l.val :=
    sum_ind (jprod s j.val t.val) (fun m h => jprod_lt h) (fun b => jprod s i.val b) l.val
  rw [e1, e2, jprod_assoc hs]

theorem bil_ev_left {n : Nat} (T : Fin n → Fin n → Fin n → K) (i : Fin n) (x : Fin n → K) (k : Fin n) :
    bil T (ev i) x k = ∑ j, x j * T i j k := by
  show ∑ p, ∑ j, ev i p * x j * T p j k = _
  refine (sum_single i _ (fun p hp => sum_eq_zero (fun j => ?_))).trans (sum_congr (fun j => ?_))
  · show ev i p * x j * T p j k = 0
    rw [show ev i p = (0 : K) from ite_eq_right hp, rzero_mul, rzero_mul]
  · show ev i i * x j * T i j k = x j * T i j k
    rw [show ev i i = (1 : K) from ite_eq_left rfl, CRing.one_mul]

theorem jT_symm (s : Nat) (i j k : Fin (s+2)) : jT K s i j k = jT K s j i k := by
  rw [jT_ind, jT_ind, jprod_comm]

theorem jT_comm (s : Nat) (x y : Fin (s+2) → K) (k : Fin (s+2)) :
    bil (jT K s) x y k = bil (jT K s) y x k := by
  show ∑ i, ∑ j, x i * y j * jT K s i j k = ∑ i, ∑ j, y i * x j * jT K s i j k
  rw [sum_comm]
  exact sum_congr (fun i => sum_congr (fun j => by rw [jT_symm s j i k, CRing.mul_comm (x j) (y i)]))

theorem jT_unit {s : Nat} (hs : 1 ≤ s) : UnitE (jT K s) (ev fz) := by
  have hl : ∀ x k, bil (jT K s) (ev fz) x k = x k := by
    intro x k
    rw [bil_ev_left]
    refine (sum_single k _ (fun j hj => ?_)).trans ?_
    · rw [jT_ind, show (fz : Fin (s+2)).val = 0 from rfl, jprod_zero_left hs j.isLt,
        ind_some_ne (fun e => hj (Fin.ext e)), rmul_zero]
    · rw [jT_ind, show (fz : Fin (s+2)).val = 0 from rfl, jprod_zero_left hs k.isLt,
        ind_some_self, rmul_one]
  exact ⟨hl, fun x k => (jT_comm s x (ev fz) k).trans (hl x k)⟩

theorem mulJ_ev (s : Nat) (i j k : Fin (s+2)) : mulJ K s (ev i) (ev j) k = ind (jprod s i.val j.val) k.val :=
  (mulJ_eq s _ _ k).trans (bil_ev (jT K s) i j k)

end

theorem jprod_XX {s i j : Nat} (h : i + j < s) : jprod s i j = some (i + j) := by
  have hi : ¬ s ≤ i := nnot_le_of_lt (Nat.lt_of_le_of_lt (nle_add_r i j) h)
  have hj : ¬ s ≤ j := nnot_le_of_lt (Nat.lt_of_le_of_lt (nle_add_l i j) h)
  unfold jprod
  rw [ite_eq_right hi, ite_eq_right hj, ite_eq_left h]

theorem jprod_XX_zero {s i j : Nat} (hi : i < s) (hj : j < s) (h : s ≤ i + j) : jprod s i j = none := by
  unfold jprod
  rw [ite_eq_right (nnot_le_of_lt hi), ite_eq_right (nnot_le_of_lt hj), ite_eq_right (nnot_lt_of_le h)]

theorem jprod_Xe {s i t : Nat} (hi : i < s) (h : i + t < 2) : jprod s i (s + t) = some (s + (i + t)) := by
  unfold jprod
  rw [ite_eq_right (nnot_le_of_lt hi), ite_eq_left (nle_add_r s t), nadd_sub_cancel_left, ite_eq_left h]

theorem jprod_Xe_zero {s i t : Nat} (hi : i < s) (h : 2 ≤ i + t) : jprod s i (s + t) = none := by
  unfold jprod
  rw [ite_eq_right (nnot_le_of_lt hi), ite_eq_left (nle_add_r s t), nadd_sub_cancel_left,
    ite_eq_right (nnot_lt_of_le h)]

theorem jprod_ee (s t t' : Nat) : jprod s (s + t) (s + t') = none := by
  unfold jprod
  rw [ite_eq_left (nle_add_r s t), ite_eq_left (nle_add_r s t')]

end LocalAlgebraRank.Js2
