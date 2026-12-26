import LocalAlgebraRank.Jsk.Mono
import LocalAlgebraRank.Js2.F2J42

/-!
# `LocalAlgebraRank.Jsk.F4J33`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.Jsk
open LocalAlgebraRank.Foundations LocalAlgebraRank.Js2 LocalAlgebraRank.J4k

inductive F4 where
  | z
  | o
  | w
  | w1

namespace F4

def add : F4 → F4 → F4
  | z, b => b
  | o, z => o
  | o, o => z
  | o, w => w1
  | o, w1 => w
  | w, z => w
  | w, o => w1
  | w, w => z
  | w, w1 => o
  | w1, z => w1
  | w1, o => w
  | w1, w => o
  | w1, w1 => z

def mul : F4 → F4 → F4
  | z, _ => z
  | o, b => b
  | w, z => z
  | w, o => w
  | w, w => w1
  | w, w1 => o
  | w1, z => z
  | w1, o => w1
  | w1, w => o
  | w1, w1 => w

def inv : F4 → F4
  | z => z
  | o => o
  | w => w1
  | w1 => w

def isZ : F4 → Bool
  | z => true
  | o => false
  | w => false
  | w1 => false

theorem o_ne_z : o ≠ z := fun h => F4.noConfusion h

end F4

instance instF4 : Field' F4 where
  add := F4.add
  mul := F4.mul
  neg := fun a => a
  sub := F4.add
  zero := F4.z
  one := F4.o
  inv := F4.inv
  isZ := F4.isZ
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  neg_add := by intro a; cases a <;> rfl
  sub_eq := by intro a b; cases a <;> cases b <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  add_mul := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  isZ_true := by
    intro a h
    cases a with
    | z => rfl
    | o => exact Bool.noConfusion h
    | w => exact Bool.noConfusion h
    | w1 => exact Bool.noConfusion h
  mul_inv := by
    intro a h
    cases a with
    | z => exact Bool.noConfusion h
    | o => rfl
    | w => rfl
    | w1 => rfl
  one_ne_zero := F4.o_ne_z

def d4 : Nat → F4
  | 0 => F4.z
  | 1 => F4.o
  | 2 => F4.w
  | _ => F4.w1

def dec4 (c : Nat) : Fin 6 → F4 := fun i => d4 (Nat.mod (Nat.div c (Nat.pow 4 i.val)) 4)

def w12u : List Nat := [1, 368, 1108, 356, 508, 136, 428, 205, 1, 137, 625, 805]
def w12v : List Nat := [1, 672, 1, 133, 821, 926, 201, 416, 1956, 364, 200, 744]
def w12w : List Nat := [1, 528, 1024, 1876, 1552, 2036, 68, 196, 1024, 2788, 3428, 3600]

def f4U (t : Fin 12) : Fin 6 → F4 := dec4 (nth w12u t.val)
def f4V (t : Fin 12) : Fin 6 → F4 := dec4 (nth w12v t.val)
def f4W (t : Fin 12) : Fin 6 → F4 := dec4 (nth w12w t.val)

theorem f4_w12_check : tcheck (jTK F4 3 3) f4U f4V f4W = true := by decide +kernel

theorem f4_j33_upper12 : LocalAlgebraRank.Js2.BilinRankLE (mulJK F4 3 3) 12 :=
  (rankK_iff 3 3 12).2 ⟨f4U, f4V, f4W, decomp_of_check (fun _ _ _ => rfl) f4_w12_check⟩

theorem f4_j33_exact_12 : LocalAlgebraRank.Js2.ExactBilinRank (mulJK F4 3 3) 12 :=
  ⟨f4_j33_upper12, fun _ h => jsk_lower_all_fields (Nat.le_succ 2) (Nat.le_refl 3) (Nat.le_refl 3) h⟩

end LocalAlgebraRank.Jsk
