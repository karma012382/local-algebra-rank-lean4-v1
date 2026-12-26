import LocalAlgebraRank.J4k.Up43
import LocalAlgebraRank.J4k.Up44
import LocalAlgebraRank.J4k.Char2
import LocalAlgebraRank.J4k.Fp

/-!
# `LocalAlgebraRank.J4k.Main`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.J4k

section
variable {K : Type} [LocalAlgebraRank.Js2.Field' K]

theorem j43_upper_char_ne2 (h2 : (2 : K) ≠ 0) (q : Fin 5 → K) (hq : ∀ i j, q i = q j → i = j) :
    LocalAlgebraRank.Js2.BilinRankLE (mulJ43 K) 14 :=
  (rank43_iff 14).2 (G43.upper (G43.mkP q) (G43.good h2 q hq))

theorem j44_upper_char_ne2 (h2 : (2 : K) ≠ 0) (q : Fin 7 → K) (hq : ∀ i j, q i = q j → i = j) :
    LocalAlgebraRank.Js2.BilinRankLE (mulJ44 K) 16 :=
  (rank44_iff 16).2 (G44.upper (G44.mkP q) (G44.good h2 q hq))

theorem j43_exact_14 (h2 : (2 : K) ≠ 0) (q : Fin 5 → K) (hq : ∀ i j, q i = q j → i = j) :
    LocalAlgebraRank.Js2.ExactBilinRank (mulJ43 K) 14 :=
  ⟨j43_upper_char_ne2 h2 q hq, fun _ h => j43_lower_14 h⟩

theorem j44_exact_16 (h2 : (2 : K) ≠ 0) (q : Fin 7 → K) (hq : ∀ i j, q i = q j → i = j) :
    LocalAlgebraRank.Js2.ExactBilinRank (mulJ44 K) 16 :=
  ⟨j44_upper_char_ne2 h2 q hq, fun _ h => j44_lower_16 h⟩

end

theorem two_ne_zero_F5 : (2 : F5) ≠ 0 := fun e => by
  have c : Nat.beq (ZP.val (2 : F5)) (ZP.val (0 : F5)) = false := rfl
  rw [e, LocalAlgebraRank.Js2.nbeq_self] at c
  exact Bool.noConfusion c

theorem two_ne_zero_F7 : (2 : F7) ≠ 0 := fun e => by
  have c : Nat.beq (ZP.val (2 : F7)) (ZP.val (0 : F7)) = false := rfl
  rw [e, LocalAlgebraRank.Js2.nbeq_self] at c
  exact Bool.noConfusion c

def qF5 : Fin 5 → F5 := fun i => (i : Fin 5)

def qF7 : Fin 7 → F7 := fun i => (i : Fin 7)

theorem j43_exact_F5 : LocalAlgebraRank.Js2.ExactBilinRank (mulJ43 F5) 14 :=
  j43_exact_14 two_ne_zero_F5 qF5 (fun _ _ h => h)

theorem j44_exact_F7 : LocalAlgebraRank.Js2.ExactBilinRank (mulJ44 F7) 16 :=
  j44_exact_16 two_ne_zero_F7 qF7 (fun _ _ h => h)

theorem j43_exact_F7 : LocalAlgebraRank.Js2.ExactBilinRank (mulJ43 F7) 14 :=
  j43_exact_14 two_ne_zero_F7 (fun i => qF7 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 5 2)⟩)
    (fun i j h => Fin.eq_of_val_eq (show i.val = j.val from congrArg (fun x : F7 => ZP.val x) h))

theorem j44_lower_F2 {r : Nat} (h : LocalAlgebraRank.Js2.BilinRankLE (mulJ44 LocalAlgebraRank.Js2.F2) r) : 16 ≤ r := j44_lower_16 h
theorem j43_lower_F2 {r : Nat} (h : LocalAlgebraRank.Js2.BilinRankLE (mulJ43 LocalAlgebraRank.Js2.F2) r) : 14 ≤ r := j43_lower_14 h

theorem two_eq_zero_F2 : (2 : LocalAlgebraRank.Js2.F2) = 0 := rfl

theorem j44_char2_collapse_F2 (a2 a3 c0 c1 c2 c3 : LocalAlgebraRank.Js2.F2) :
    ∀ l, mulJ44 LocalAlgebraRank.Js2.F2 (w44 a2 a3 c0 c1 c2 c3) (w44 a2 a3 c0 c1 c2 c3) l = 0 :=
  j44_char2_sq_collapse_field two_eq_zero_F2 a2 a3 c0 c1 c2 c3

end LocalAlgebraRank.J4k
