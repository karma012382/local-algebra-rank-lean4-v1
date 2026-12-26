import LocalAlgebraRank.Js2.J42
import LocalAlgebraRank.Js2.Lower
import LocalAlgebraRank.Js2.C42S
import LocalAlgebraRank.Js2.D42

/-!
# `LocalAlgebraRank.Js2.F2J42`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.Js2
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit LocalAlgebraRank.NilPeel LocalAlgebraRank.TightPlusOne

def fb : F2 → Nat
  | F2.e0 => 0
  | F2.e1 => 1

def enc (x : Fin 6 → F2) : Nat :=
  C42.mk (fb (x j0)) (fb (x j1)) (fb (x j2)) (fb (x j3)) (fb (x j4)) (fb (x j5))

def bitF (b : Nat) : F2 := cond (Nat.beq b 1) F2.e1 F2.e0

def dec (n : Nat) : Fin 6 → F2 :=
  v6 (bitF (C42.b0 n)) (bitF (C42.b1 n)) (bitF (C42.b2 n)) (bitF (C42.b3 n)) (bitF (C42.b4 n)) (bitF (C42.b5 n))

theorem v6_eta {K : Type} [Field' K] (x : Fin 6 → K) : ∀ q, x q = v6 (x j0) (x j1) (x j2) (x j3) (x j4) (x j5) q :=
  forall6 rfl rfl rfl rfl rfl rfl

theorem enc_congr {x y : Fin 6 → F2} (h : ∀ q, x q = y q) : enc x = enc y := by
  unfold enc; rw [h j0, h j1, h j2, h j3, h j4, h j5]

theorem decenc_gen : ∀ c0 c1 c2 c3 c4 c5 : F2, ∀ q,
    dec (C42.mk (fb c0) (fb c1) (fb c2) (fb c3) (fb c4) (fb c5)) q = v6 c0 c1 c2 c3 c4 c5 q := by
  intro c0 c1 c2 c3 c4 c5
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;>
    exact forall6 rfl rfl rfl rfl rfl rfl

theorem decenc (x : Fin 6 → F2) : ∀ q, dec (enc x) q = x q := fun q =>
  (decenc_gen (x j0) (x j1) (x j2) (x j3) (x j4) (x j5) q).trans (v6_eta x q).symm

theorem enc_lt_gen : ∀ c0 c1 c2 c3 c4 c5 : F2,
    Nat.blt (C42.mk (fb c0) (fb c1) (fb c2) (fb c3) (fb c4) (fb c5)) 64 = true := by
  intro c0 c1 c2 c3 c4 c5
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> rfl

theorem enc_lt (x : Fin 6 → F2) : enc x < 64 :=
  Nat.le_of_ble_eq_true (enc_lt_gen (x j0) (x j1) (x j2) (x j3) (x j4) (x j5))

def beqB (x y : Bool) : Bool := cond x y (!y)

theorem beqB_sound {x y : Bool} (h : beqB x y = true) : x = y := by
  cases x <;> cases y
  · rfl
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · rfl

def mul42F (x y : Fin 6 → F2) : Fin 6 → F2 :=
  v6 (x j0 * y j0) (x j0 * y j1 + x j1 * y j0) (x j0 * y j2 + x j1 * y j1 + x j2 * y j0)
    (x j0 * y j3 + x j1 * y j2 + x j2 * y j1 + x j3 * y j0) (x j0 * y j4 + x j4 * y j0)
    (x j0 * y j5 + x j1 * y j4 + x j4 * y j1 + x j5 * y j0)

def chkEnc : Bool := C42.allLT 64 (fun n => Nat.beq (enc (dec n)) n)
def chkMul : Bool :=
  C42.allLT 64 (fun a => C42.allLT 64 (fun b => Nat.beq (enc (mul42F (dec a) (dec b))) (C42.mulN a b)))
def chkAdd : Bool :=
  C42.allLT 64 (fun a => C42.allLT 64 (fun b => Nat.beq (enc (fun q => dec a q + dec b q)) (C42.xr a b)))
def chkPar : Bool :=
  C42.allLT 64 (fun f => C42.allLT 64 (fun a =>
    beqB (Nat.beq (C42.par f a) 0) (FieldOps.isZ (LocalAlgebraRank.Foundations.dot (dec f) (dec a)))))

theorem chkEnc_ok : chkEnc = true := by decide +kernel
theorem chkMul_ok : chkMul = true := by decide +kernel
theorem chkAdd_ok : chkAdd = true := by decide +kernel
theorem chkPar_ok : chkPar = true := by decide +kernel

theorem cov42_ok : C42.allLT 64 (fun a => C42.allLT 64 (fun b =>
    !(C42.sp2 1 a b) || C42.memP C42.certs42 a b || C42.memP C42.certs42 b a)) = true := by decide +kernel

theorem mul42F_congr {x x' y y' : Fin 6 → F2} (hx : ∀ q, x q = x' q) (hy : ∀ q, y q = y' q) :
    ∀ q, mul42F x y q = mul42F x' y' q := by
  intro q
  unfold mul42F
  rw [hx j0, hx j1, hx j2, hx j3, hx j4, hx j5, hy j0, hy j1, hy j2, hy j3, hy j4, hy j5]

theorem enc_mul (x y : Fin 6 → F2) : enc (bil (jT F2 4) x y) = C42.mulN (enc x) (enc y) := by
  have h1 : ∀ q, bil (jT F2 4) x y q = mul42F x y q :=
    forall6 (m42_0 x y) (m42_1 x y) (m42_2 x y) (m42_3 x y) (m42_4 x y) (m42_5 x y)
  have h2 := mul42F_congr (fun q => (decenc x q).symm) (fun q => (decenc y q).symm)
  rw [enc_congr h1, enc_congr h2]
  exact C42.beq_eq (C42.allLT_sound 64 (C42.allLT_sound 64 chkMul_ok _ (enc_lt x)) _ (enc_lt y))

theorem enc_add (z z' : Fin 6 → F2) : enc (fun q => z q + z' q) = C42.xr (enc z) (enc z') := by
  have h : ∀ q, z q + z' q = dec (enc z) q + dec (enc z') q := fun q => by rw [decenc z q, decenc z' q]
  rw [enc_congr h]
  exact C42.beq_eq (C42.allLT_sound 64 (C42.allLT_sound 64 chkAdd_ok _ (enc_lt z)) _ (enc_lt z'))

theorem f2_00 (a b : F2) : F2.e0 * a + F2.e0 * b = F2.e0 := by cases a <;> cases b <;> rfl
theorem f2_10 (a b : F2) : F2.e1 * a + F2.e0 * b = a := by cases a <;> cases b <;> rfl
theorem f2_01 (a b : F2) : F2.e0 * a + F2.e1 * b = b := by cases a <;> cases b <;> rfl
theorem f2_11 (a b : F2) : F2.e1 * a + F2.e1 * b = a + b := by cases a <;> cases b <;> rfl

theorem enc_e0 : enc (fun _ => F2.e0) = 0 := rfl

theorem enc_lin (c c' : F2) (z z' : Fin 6 → F2) :
    C42.sp2 (enc (fun q => c * z q + c' * z' q)) (enc z) (enc z') = true := by
  cases c <;> cases c'
  · rw [enc_congr (fun q => f2_00 (z q) (z' q)), enc_e0]; rfl
  · rw [enc_congr (fun q => f2_01 (z q) (z' q))]
    exact C42.or_r (C42.or_r (C42.or_l (C42.beq_self _)))
  · rw [enc_congr (fun q => f2_10 (z q) (z' q))]
    exact C42.or_r (C42.or_l (C42.beq_self _))
  · rw [enc_congr (fun q => f2_11 (z q) (z' q)), enc_add]
    exact C42.or_r (C42.or_r (C42.or_r (C42.beq_self _)))

theorem span_bridge (U : Fin 6 → Fin 6 → F2)
    (hU : ∀ φ : Fin 6 → F2, (∀ k, LocalAlgebraRank.Foundations.dot φ (U k) = 0) → ∀ i, φ i = 0) :
    ∀ f, C42.okF f = true → ∃ k, Nat.beq (C42.par f (enc (U k))) 0 = false := by
  intro f hf
  have hf64 : f < 64 := Nat.le_of_ble_eq_true (C42.and_r hf)
  have hf0 : f ≠ 0 := fun h => by
    have h1 := C42.and_l hf
    rw [h] at h1
    exact Bool.noConfusion h1
  cases fin_or (fun k => fzero_em (LocalAlgebraRank.Foundations.dot (dec f) (U k))) with
  | inl hall =>
    exfalso
    have hz := hU (dec f) hall
    have e1 : enc (dec f) = 0 := (enc_congr hz).trans enc_e0
    have e2 : enc (dec f) = f := C42.beq_eq (C42.allLT_sound 64 chkEnc_ok f hf64)
    exact hf0 (e2.symm.trans e1)
  | inr hex =>
    obtain ⟨k, hk⟩ := hex
    refine ⟨k, ?_⟩
    have hp := beqB_sound (C42.allLT_sound 64 (C42.allLT_sound 64 chkPar_ok f hf64) (enc (U k)) (enc_lt (U k)))
    rw [hp, dot_congr (fun _ => rfl) (decenc (U k))]
    exact isZ_of_ne hk

theorem enc_unit {x : Fin 6 → F2} (h : ∀ q, x q = ev j0 q) : enc x = 1 := (enc_congr h).trans rfl

theorem plc_none_f2 (h : Plc (jT F2 4) (ev j0)) : False := by
  obtain ⟨U, V, Z1, Z2, k0, l0, hU0, hV0, hUb, hVb, hUV⟩ := h
  let P : C42.PN := ⟨fun k => enc (U k), fun k => enc (Z1 k), fun l => enc (V l), fun l => enc (Z2 l), k0, l0⟩
  have HP : C42.Place P :=
    { good :=
        { hc := fun k l => by
            obtain ⟨c, c', hcc⟩ := hUV k l
            show C42.sp2 (C42.mulN (enc (U k)) (enc (V l))) (enc (Z1 k)) (enc (Z2 l)) = true
            rw [← enc_mul, enc_congr (x := bil (jT F2 4) (U k) (V l)) hcc]
            exact enc_lin c c' (Z1 k) (Z2 l)
          hu := span_bridge U hUb
          hv := span_bridge V hVb }
      bu := fun k => enc_lt (U k)
      bz := fun k => enc_lt (Z1 k)
      bv := fun l => enc_lt (V l)
      bd := fun l => enc_lt (Z2 l)
      hk0 := enc_unit hU0
      hl0 := enc_unit hV0 }
  exact C42.noPlace_of C42.certs42 C42.certs42_ok cov42_ok HP

theorem no11_f2 : ¬ LocalAlgebraRank.Foundations.BilinRankLE (bil (jT F2 4)) 11 := fun h =>
  absurd (j2_lower_bil (K := F2) 4 (Nat.le_succ 3) h) (by decide)

theorem j42_no12 : ¬ BilinRankLE (mulJ F2 4) 12 := by
  intro h
  obtain ⟨u, v, w, hd⟩ := (rankJ_iff 4 12).1 h
  exact plc_none_f2 (lemma3 calg42 (rfl : 5 + 6 = 11) (Nat.le_refl 12) no11_f2 hd)

def nth : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, n+1 => nth l n

def w13u : List Nat := [7, 18, 16, 8, 4, 36, 9, 1, 1, 19, 11, 17, 10]
def w13v : List Nat := [3, 19, 17, 5, 2, 1, 5, 12, 38, 18, 4, 16, 4]
def w13w : List Nat := [36, 38, 54, 45, 44, 32, 37, 8, 32, 6, 9, 22, 1]

def wU (t : Fin 13) : Fin 6 → F2 := dec (nth w13u t.val)
def wV (t : Fin 13) : Fin 6 → F2 := dec (nth w13v t.val)
def wW (t : Fin 13) : Fin 6 → F2 := dec (nth w13w t.val)

theorem w13_check : tcheck (jT F2 4) wU wV wW = true := by decide +kernel

theorem j42_upper13 : BilinRankLE (mulJ F2 4) 13 :=
  (rankJ_iff 4 13).2 ⟨wU, wV, wW, decomp_of_check (fun _ _ _ => rfl) w13_check⟩

theorem j42_f2_lower : ∀ r, BilinRankLE (mulJ F2 4) r → 13 ≤ r := by
  intro r h
  have h12 : 12 ≤ r := j2_lower (s := 4) (Nat.le_succ 3) h
  cases Nat.eq_or_lt_of_le h12 with
  | inl e =>
    rw [← e] at h
    exact absurd h j42_no12
  | inr hlt => exact hlt

theorem j42_f2_exact_13 : ExactBilinRank (mulJ F2 4) 13 := ⟨j42_upper13, j42_f2_lower⟩

end LocalAlgebraRank.Js2
