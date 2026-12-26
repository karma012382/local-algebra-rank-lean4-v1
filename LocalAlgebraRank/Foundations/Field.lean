import LocalAlgebraRank.Foundations.Ring

/-!
# `LocalAlgebraRank.Foundations.Field`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.Foundations

class FieldOps (F : Type) where
  inv : F → F
  isZ : F → Bool

class Fld (F : Type) [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [FieldOps F] : Prop
    extends CRing F where
  isZ_true : ∀ a : F, FieldOps.isZ a = true → a = 0
  mul_inv : ∀ a : F, FieldOps.isZ a = false → a * FieldOps.inv a = 1
  one_ne_zero : (1 : F) ≠ 0

section
variable {F : Type} [Add F] [Mul F] [Neg F] [Sub F] [∀ n, OfNat F n] [FieldOps F] [Fld F]

theorem isZ_false {a : F} (h : FieldOps.isZ a = false) : a ≠ 0 := by
  intro e
  have h1 := Fld.mul_inv a h
  rw [e, rzero_mul] at h1
  exact Fld.one_ne_zero h1.symm

theorem isZ_of_ne {a : F} (h : a ≠ 0) : FieldOps.isZ a = false := by
  cases e : FieldOps.isZ a with
  | false => rfl
  | true => exact absurd (Fld.isZ_true a e) h

theorem isZ_of_eq {a : F} (h : a = 0) : FieldOps.isZ a = true := by
  cases e : FieldOps.isZ a with
  | true => rfl
  | false => exact absurd h (isZ_false e)

theorem fzero_em (a : F) : a = 0 ∨ a ≠ 0 := by
  cases e : FieldOps.isZ a with
  | true => exact Or.inl (Fld.isZ_true a e)
  | false => exact Or.inr (isZ_false e)

instance decZero (a : F) : Decidable (a = 0) :=
  match e : FieldOps.isZ a with
  | true => isTrue (Fld.isZ_true a e)
  | false => isFalse (isZ_false e)

theorem fmul_inv {a : F} (h : a ≠ 0) : a * FieldOps.inv a = 1 := Fld.mul_inv a (isZ_of_ne h)

theorem finv_mul {a : F} (h : a ≠ 0) : FieldOps.inv a * a = 1 := by
  rw [CRing.mul_comm]; exact fmul_inv h

theorem fmul_eq_zero {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases fzero_em a with
  | inl ha => exact Or.inl ha
  | inr ha =>
    refine Or.inr ?_
    have h1 : FieldOps.inv a * (a * b) = b := by
      rw [← CRing.mul_assoc, finv_mul ha, CRing.one_mul]
    rw [← h1, h, rmul_zero]

theorem fmul_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h =>
  match fmul_eq_zero h with
  | Or.inl e => ha e
  | Or.inr e => hb e

theorem finv_ne_zero {a : F} (h : a ≠ 0) : FieldOps.inv a ≠ 0 := by
  intro e
  have h1 := fmul_inv h
  rw [e, rmul_zero] at h1
  exact Fld.one_ne_zero h1.symm

theorem fneg_ne_zero {a : F} (h : a ≠ 0) : -a ≠ 0 := by
  intro e
  apply h
  rw [← rneg_neg a, e, rneg_zero]

theorem fsub_eq_zero {a b : F} (h : a - b = 0) : a = b := req_of_sub_zero h

theorem fsub_ne_zero {a b : F} (h : a ≠ b) : a - b ≠ 0 := fun e => h (req_of_sub_zero e)

theorem fmul_left_cancel {a b c : F} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : a * (b - c) = 0 := by
    rw [CRing.sub_eq, rmul_add, rmul_neg, h, radd_neg]
  cases fmul_eq_zero h1 with
  | inl e => exact absurd e ha
  | inr e => exact req_of_sub_zero e

end

inductive F2 where
  | f0
  | f1

namespace F2

def add : F2 → F2 → F2
  | f0, b => b
  | f1, f0 => f1
  | f1, f1 => f0

def mul : F2 → F2 → F2
  | f0, _ => f0
  | f1, b => b

def ofNat : Nat → F2
  | 0 => f0
  | n+1 => add (ofNat n) f1

instance : Add F2 := ⟨add⟩
instance : Mul F2 := ⟨mul⟩
instance : Neg F2 := ⟨fun a => a⟩
instance : Sub F2 := ⟨add⟩
instance (n : Nat) : OfNat F2 n := ⟨ofNat n⟩
instance : FieldOps F2 := ⟨fun a => a, fun a => match a with | f0 => true | f1 => false⟩

def beq : F2 → F2 → Bool
  | f0, f0 => true
  | f1, f1 => true
  | _, _ => false

theorem f0_ne_f1 : f0 ≠ f1 := fun h => F2.noConfusion h

instance : DecidableEq F2 := fun a b =>
  match a, b with
  | f0, f0 => isTrue rfl
  | f1, f1 => isTrue rfl
  | f0, f1 => isFalse f0_ne_f1
  | f1, f0 => isFalse (fun h => f0_ne_f1 h.symm)

theorem beq_sound : ∀ {a b : F2}, beq a b = true → a = b
  | f0, f0, _ => rfl
  | f1, f1, _ => rfl
  | f0, f1, h => Bool.noConfusion h
  | f1, f0, h => Bool.noConfusion h

instance : Fld F2 where
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  neg_add := fun a => by cases a <;> rfl
  sub_eq := fun a b => rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  add_mul := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  nat_succ := fun _ => rfl
  isZ_true := fun a h => by cases a with | f0 => rfl | f1 => exact Bool.noConfusion h
  mul_inv := fun a h => by cases a with | f0 => exact Bool.noConfusion h | f1 => rfl
  one_ne_zero := fun h => f0_ne_f1 h.symm

theorem add_self (a : F2) : a + a = 0 := by cases a <;> rfl

theorem mul_self (a : F2) : a * a = a := by cases a <;> rfl

end F2

inductive F3 where
  | f0
  | f1
  | f2

namespace F3

def add : F3 → F3 → F3
  | f0, b => b
  | f1, f0 => f1
  | f1, f1 => f2
  | f1, f2 => f0
  | f2, f0 => f2
  | f2, f1 => f0
  | f2, f2 => f1

def neg : F3 → F3
  | f0 => f0
  | f1 => f2
  | f2 => f1

def mul : F3 → F3 → F3
  | f0, _ => f0
  | f1, b => b
  | f2, b => neg b

def ofNat : Nat → F3
  | 0 => f0
  | n+1 => add (ofNat n) f1

instance : Add F3 := ⟨add⟩
instance : Mul F3 := ⟨mul⟩
instance : Neg F3 := ⟨neg⟩
instance : Sub F3 := ⟨fun a b => add a (neg b)⟩
instance (n : Nat) : OfNat F3 n := ⟨ofNat n⟩
instance : FieldOps F3 := ⟨fun a => a, fun a => match a with | f0 => true | _ => false⟩

def beq : F3 → F3 → Bool
  | f0, f0 => true
  | f1, f1 => true
  | f2, f2 => true
  | _, _ => false

theorem f0_ne_f1 : f0 ≠ f1 := fun h => F3.noConfusion h
theorem f0_ne_f2 : f0 ≠ f2 := fun h => F3.noConfusion h
theorem f1_ne_f2 : f1 ≠ f2 := fun h => F3.noConfusion h

instance : DecidableEq F3 := fun a b =>
  match a, b with
  | f0, f0 => isTrue rfl
  | f1, f1 => isTrue rfl
  | f2, f2 => isTrue rfl
  | f0, f1 => isFalse f0_ne_f1
  | f0, f2 => isFalse f0_ne_f2
  | f1, f2 => isFalse f1_ne_f2
  | f1, f0 => isFalse (fun h => f0_ne_f1 h.symm)
  | f2, f0 => isFalse (fun h => f0_ne_f2 h.symm)
  | f2, f1 => isFalse (fun h => f1_ne_f2 h.symm)

theorem beq_sound : ∀ {a b : F3}, beq a b = true → a = b
  | f0, f0, _ => rfl
  | f1, f1, _ => rfl
  | f2, f2, _ => rfl
  | f0, f1, h => Bool.noConfusion h
  | f0, f2, h => Bool.noConfusion h
  | f1, f0, h => Bool.noConfusion h
  | f1, f2, h => Bool.noConfusion h
  | f2, f0, h => Bool.noConfusion h
  | f2, f1, h => Bool.noConfusion h

instance : Fld F3 where
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  neg_add := fun a => by cases a <;> rfl
  sub_eq := fun a b => rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  add_mul := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  nat_succ := fun _ => rfl
  isZ_true := fun a h => by cases a with | f0 => rfl | f1 => exact Bool.noConfusion h | f2 => exact Bool.noConfusion h
  mul_inv := fun a h => by cases a with | f0 => exact Bool.noConfusion h | f1 => rfl | f2 => rfl
  one_ne_zero := fun h => f0_ne_f1 h.symm

theorem three_eq_zero : (3 : F3) = 0 := rfl

theorem sq_add_sq {a b : F3} (h : a * a + b * b = 0) : a = 0 ∧ b = 0 := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | exact F3.noConfusion h

end F3

end LocalAlgebraRank.Foundations
