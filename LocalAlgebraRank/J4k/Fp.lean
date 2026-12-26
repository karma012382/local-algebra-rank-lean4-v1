import LocalAlgebraRank.Js2.Alg
import LocalAlgebraRank.Foundations.Rank
import LocalAlgebraRank.MatrixKit.Tools

/-!
# `LocalAlgebraRank.J4k.Fp`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.J4k
open LocalAlgebraRank.Foundations

def ZP (n : Nat) : Type := Fin (n+1)

namespace ZP
variable {n : Nat}

def mk' (n v : Nat) : ZP n := ⟨v % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩
def val (a : ZP n) : Nat := Fin.val (n := n+1) a
def add (a b : ZP n) : ZP n := mk' n (val a + val b)
def mul (a b : ZP n) : ZP n := mk' n (val a * val b)
def neg (a : ZP n) : ZP n := mk' n (n + 1 - val a)
def zero (n : Nat) : ZP n := mk' n 0
def one (n : Nat) : ZP n := mk' n 1
def pw (a : ZP n) : Nat → ZP n
  | 0 => one n
  | k+1 => mul (pw a k) a
def inv (a : ZP n) : ZP n := pw a (n - 1)
def isZ (a : ZP n) : Bool := Nat.beq (val a) 0
def eqB (a b : ZP n) : Bool := Nat.beq (val a) (val b)

theorem eq_of_eqB {a b : ZP n} (h : eqB a b = true) : a = b :=
  Fin.eq_of_val_eq (Nat.eq_of_beq_eq_true h)

def all (n : Nat) (f : ZP n → Bool) : Bool := allFin (n+1) f
theorem all_sound {f : ZP n → Bool} (h : all n f = true) (a : ZP n) : f a = true := allFin_sound h a

def chkField (n : Nat) : Bool :=
  all n (fun a => all n (fun b => eqB (add a b) (add b a))) &&
  (all n (fun a => all n (fun b => all n (fun c => eqB (add (add a b) c) (add a (add b c))))) &&
  (all n (fun a => eqB (add (zero n) a) a) &&
  (all n (fun a => eqB (add (neg a) a) (zero n)) &&
  (all n (fun a => all n (fun b => eqB (mul a b) (mul b a))) &&
  (all n (fun a => all n (fun b => all n (fun c => eqB (mul (mul a b) c) (mul a (mul b c))))) &&
  (all n (fun a => eqB (mul (one n) a) a) &&
  (all n (fun a => all n (fun b => all n (fun c => eqB (mul (add a b) c) (add (mul a c) (mul b c))))) &&
  (all n (fun a => isZ a || eqB (mul a (inv a)) (one n)) &&
  !(isZ (one n))))))))))

theorem band {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := LocalAlgebraRank.MatrixKit.band_split h

@[instance_reducible] def field (n : Nat) (hc : chkField n = true) : LocalAlgebraRank.Js2.Field' (ZP n) :=
  have c1 := band hc
  have c2 := band c1.2
  have c3 := band c2.2
  have c4 := band c3.2
  have c5 := band c4.2
  have c6 := band c5.2
  have c7 := band c6.2
  have c8 := band c7.2
  have c9 := band c8.2
  { add := add, mul := mul, neg := neg, sub := fun a b => add a (neg b)
    zero := zero n, one := one n, inv := inv, isZ := isZ
    add_comm := fun a b => eq_of_eqB (all_sound (all_sound c1.1 a) b)
    add_assoc := fun a b c => eq_of_eqB (all_sound (all_sound (all_sound c2.1 a) b) c)
    zero_add := fun a => eq_of_eqB (all_sound c3.1 a)
    neg_add := fun a => eq_of_eqB (all_sound c4.1 a)
    sub_eq := fun _ _ => rfl
    mul_comm := fun a b => eq_of_eqB (all_sound (all_sound c5.1 a) b)
    mul_assoc := fun a b c => eq_of_eqB (all_sound (all_sound (all_sound c6.1 a) b) c)
    one_mul := fun a => eq_of_eqB (all_sound c7.1 a)
    add_mul := fun a b c => eq_of_eqB (all_sound (all_sound (all_sound c8.1 a) b) c)
    isZ_true := fun a h => Fin.eq_of_val_eq (Nat.eq_of_beq_eq_true h)
    mul_inv := fun a h => by
      have e := all_sound c9.1 a
      rw [h] at e
      exact eq_of_eqB e
    one_ne_zero := fun e => by
      have c := c9.2
      rw [e] at c
      exact Bool.noConfusion c }

end ZP

def F5 : Type := ZP 4

def F7 : Type := ZP 6

instance instF5 : LocalAlgebraRank.Js2.Field' F5 := ZP.field 4 rfl
instance instF7 : LocalAlgebraRank.Js2.Field' F7 := ZP.field 6 rfl

end LocalAlgebraRank.J4k
