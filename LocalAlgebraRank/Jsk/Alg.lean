import LocalAlgebraRank.Jsk.Table
import LocalAlgebraRank.J4k.Lower

/-!
# `LocalAlgebraRank.Jsk.Alg`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.Jsk
open LocalAlgebraRank.Foundations LocalAlgebraRank.NilPeel LocalAlgebraRank.Js2 LocalAlgebraRank.J4k

section
variable {K : Type} [Field' K]

def tv (K : Type) [Field' K] (s k N : Nat) (i j l : Fin N) : K := ind (jprodK s k i.val j.val) l.val

theorem jTK_eq_tv (s k : Nat) (i j l : Fin (s+k)) : jTK K s k i j l = tv K s k (s+k) i j l := rfl

theorem tv_assoc {s k N : Nat} (hs : k ≤ s) (hN : s + k = N) : Assoc (tv K s k N) := by
  have hlt : ∀ (a b : Fin N) m, jprodK s k a.val b.val = some m → m < N := fun _ _ _ h =>
    Nat.lt_of_lt_of_le (jprodK_lt h) (Nat.le_of_eq hN)
  apply assoc_of_struct
  intro i j t l
  have e1 : ∑ a, tv K s k N i j a * tv K s k N a t l
      = ind (Option.bind (jprodK s k i.val j.val) (fun a => jprodK s k a t.val)) l.val :=
    sum_ind (jprodK s k i.val j.val) (hlt i j) (fun a => jprodK s k a t.val) l.val
  have e2 : ∑ a, tv K s k N j t a * tv K s k N i a l
      = ind (Option.bind (jprodK s k j.val t.val) (fun b => jprodK s k i.val b)) l.val :=
    sum_ind (jprodK s k j.val t.val) (hlt j t) (fun b => jprodK s k i.val b) l.val
  rw [e1, e2, jprodK_assoc hs]

theorem tv_symm (s k N : Nat) (i j l : Fin N) : tv K s k N i j l = tv K s k N j i l := by
  show ind (jprodK s k i.val j.val) l.val = ind (jprodK s k j.val i.val) l.val
  rw [jprodK_comm]

theorem tv_comm (s k N : Nat) (x y : Fin N → K) (l : Fin N) :
    bil (tv K s k N) x y l = bil (tv K s k N) y x l := by
  show ∑ i, ∑ j, x i * y j * tv K s k N i j l = ∑ i, ∑ j, y i * x j * tv K s k N i j l
  rw [sum_comm]
  exact sum_congr (fun i => sum_congr (fun j => by rw [tv_symm s k N j i l, CRing.mul_comm (x j) (y i)]))

theorem tv_unit {s k N : Nat} (hs : 1 ≤ s) (hN : s + k = N) (h0 : 0 < N) :
    UnitE (tv K s k N) (ev ⟨0, h0⟩) := by
  have hj : ∀ j : Fin N, jprodK s k 0 j.val = some j.val := fun j =>
    jprodK_zero_left hs (Nat.lt_of_lt_of_le j.isLt (Nat.le_of_eq hN.symm))
  have hl : ∀ x l, bil (tv K s k N) (ev ⟨0, h0⟩) x l = x l := by
    intro x l
    rw [bil_ev_left]
    refine (sum_single l _ (fun j hj' => ?_)).trans ?_
    · show x j * ind (jprodK s k 0 j.val) l.val = 0
      rw [hj j, ind_some_ne (fun e => hj' (Fin.ext e)), rmul_zero]
    · show x l * ind (jprodK s k 0 l.val) l.val = x l
      rw [hj l, ind_some_self, rmul_one]
  exact ⟨hl, fun x l => (tv_comm s k N x (ev ⟨0, h0⟩) l).trans (hl x l)⟩

theorem mulJK_comm (s k : Nat) (x y : Fin (s+k) → K) (l : Fin (s+k)) :
    mulJK K s k x y l = mulJK K s k y x l :=
  (mulJK_eq s k x y l).trans ((tv_comm s k (s+k) x y l).trans (mulJK_eq s k y x l).symm)

theorem mulJK_assoc {s k : Nat} (hk : k ≤ s) (x y z : Fin (s+k) → K) (l : Fin (s+k)) :
    mulJK K s k (mulJK K s k x y) z l = mulJK K s k x (mulJK K s k y z) l := by
  have hA : Assoc (jTK K s k) := tv_assoc hk rfl
  calc mulJK K s k (mulJK K s k x y) z l = bil (jTK K s k) (mulJK K s k x y) z l := mulJK_eq s k _ z l
    _ = bil (jTK K s k) (bil (jTK K s k) x y) z l :=
        bil_ext (jTK K s k) (fun q => mulJK_eq s k x y q) (fun _ => rfl) l
    _ = bil (jTK K s k) x (bil (jTK K s k) y z) l := hA x y z l
    _ = bil (jTK K s k) x (mulJK K s k y z) l :=
        bil_ext (jTK K s k) (fun _ => rfl) (fun q => (mulJK_eq s k y z q).symm) l
    _ = mulJK K s k x (mulJK K s k y z) l := (mulJK_eq s k x _ l).symm

theorem one_eq_ev {N : Nat} (h0 : 0 < N) (i : Fin N) :
    (if i.val = 0 then (1 : K) else 0) = ev ⟨0, h0⟩ i := by
  by_cases h : i.val = 0
  · rw [ite_eq_left h, show ev ⟨0, h0⟩ i = (1 : K) from ite_eq_left (Fin.ext h)]
  · rw [ite_eq_right h, show ev ⟨0, h0⟩ i = (0 : K) from ite_eq_right (fun e => h (congrArg Fin.val e))]

theorem mulJK_one {s k : Nat} (hs : 1 ≤ s) (x : Fin (s+k) → K) (l : Fin (s+k)) :
    mulJK K s k (fun i => if i.val = 0 then 1 else 0) x l = x l ∧
    mulJK K s k x (fun i => if i.val = 0 then 1 else 0) l = x l := by
  have h0 : 0 < s + k := Nat.lt_of_lt_of_le hs (nle_add_r s k)
  have hu : UnitE (jTK K s k) (ev ⟨0, h0⟩) := tv_unit hs rfl h0
  constructor
  · rw [mulJK_eq]
    exact (bil_ext (jTK K s k) (fun i => one_eq_ev h0 i) (fun _ => rfl) l).trans (hu.1 x l)
  · rw [mulJK_eq]
    exact (bil_ext (jTK K s k) (fun _ => rfl) (fun i => one_eq_ev h0 i) l).trans (hu.2 x l)

theorem mulJK_two (s : Nat) : mulJK K s 2 = mulJ K s := rfl

end

end LocalAlgebraRank.Jsk
