import LocalAlgebraRank.Js2.F2J42
import LocalAlgebraRank.Jsk.J33
import LocalAlgebraRank.Jsk.Mono
import LocalAlgebraRank.Jsk.C33S
import LocalAlgebraRank.Jsk.D33

/-!
# `LocalAlgebraRank.Jsk.F2J33`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false

namespace LocalAlgebraRank.Jsk
open LocalAlgebraRank.Foundations LocalAlgebraRank.MatrixKit LocalAlgebraRank.ReindexKit LocalAlgebraRank.NilPeel LocalAlgebraRank.TightPlusOne LocalAlgebraRank.Js2 LocalAlgebraRank.J4k

def mul33F (x y : Fin 6 → LocalAlgebraRank.Js2.F2) : Fin 6 → LocalAlgebraRank.Js2.F2 :=
  v6 (x j0 * y j0) (x j0 * y j1 + x j1 * y j0) (x j0 * y j2 + x j1 * y j1 + x j2 * y j0)
    (x j0 * y j3 + x j3 * y j0) (x j0 * y j4 + x j1 * y j3 + x j3 * y j1 + x j4 * y j0)
    (x j0 * y j5 + x j1 * y j4 + x j2 * y j3 + x j3 * y j2 + x j4 * y j1 + x j5 * y j0)

def chkMul33 : Bool :=
  C33.allLT 64 (fun a => C33.allLT 64 (fun b => Nat.beq (enc (mul33F (dec a) (dec b))) (C33.mulN a b)))
def chkAdd33 : Bool :=
  C33.allLT 64 (fun a => C33.allLT 64 (fun b => Nat.beq (enc (fun q => dec a q + dec b q)) (C33.xr a b)))
def chkPar33 : Bool :=
  C33.allLT 64 (fun f => C33.allLT 64 (fun a =>
    LocalAlgebraRank.Js2.beqB (Nat.beq (C33.par f a) 0) (FieldOps.isZ (LocalAlgebraRank.Foundations.dot (dec f) (dec a)))))

theorem chkMul33_ok : chkMul33 = true := by decide +kernel
theorem chkAdd33_ok : chkAdd33 = true := by decide +kernel
theorem chkPar33_ok : chkPar33 = true := by decide +kernel

theorem cov33_ok : C33.allLT 64 (fun a => C33.allLT 64 (fun b =>
    !(C33.sp2 1 a b) || C33.memP C33.certs33 a b || C33.memP C33.certs33 b a)) = true := by decide +kernel

theorem mul33F_congr {x x' y y' : Fin 6 → LocalAlgebraRank.Js2.F2} (hx : ∀ q, x q = x' q) (hy : ∀ q, y q = y' q) :
    ∀ q, mul33F x y q = mul33F x' y' q := by
  intro q
  unfold mul33F
  rw [hx j0, hx j1, hx j2, hx j3, hx j4, hx j5, hy j0, hy j1, hy j2, hy j3, hy j4, hy j5]

theorem enc_mul33 (x y : Fin 6 → LocalAlgebraRank.Js2.F2) : enc (bil (jTK LocalAlgebraRank.Js2.F2 3 3) x y) = C33.mulN (enc x) (enc y) := by
  have h1 : ∀ q, bil (jTK LocalAlgebraRank.Js2.F2 3 3) x y q = mul33F x y q :=
    forall6 (m33_0 x y) (m33_1 x y) (m33_2 x y) (m33_3 x y) (m33_4 x y) (m33_5 x y)
  have h2 := mul33F_congr (fun q => (decenc x q).symm) (fun q => (decenc y q).symm)
  rw [enc_congr h1, enc_congr h2]
  exact C33.beq_eq (C33.allLT_sound 64 (C33.allLT_sound 64 chkMul33_ok _ (enc_lt x)) _ (enc_lt y))

theorem enc_add33 (z z' : Fin 6 → LocalAlgebraRank.Js2.F2) : enc (fun q => z q + z' q) = C33.xr (enc z) (enc z') := by
  have h : ∀ q, z q + z' q = dec (enc z) q + dec (enc z') q := fun q => by rw [decenc z q, decenc z' q]
  rw [enc_congr h]
  exact C33.beq_eq (C33.allLT_sound 64 (C33.allLT_sound 64 chkAdd33_ok _ (enc_lt z)) _ (enc_lt z'))

theorem enc_lin33 (c c' : LocalAlgebraRank.Js2.F2) (z z' : Fin 6 → LocalAlgebraRank.Js2.F2) :
    C33.sp2 (enc (fun q => c * z q + c' * z' q)) (enc z) (enc z') = true := by
  cases c <;> cases c'
  · rw [enc_congr (fun q => f2_00 (z q) (z' q)), enc_e0]; rfl
  · rw [enc_congr (fun q => f2_01 (z q) (z' q))]
    exact C33.or_r (C33.or_r (C33.or_l (C33.beq_self _)))
  · rw [enc_congr (fun q => f2_10 (z q) (z' q))]
    exact C33.or_r (C33.or_l (C33.beq_self _))
  · rw [enc_congr (fun q => f2_11 (z q) (z' q)), enc_add33]
    exact C33.or_r (C33.or_r (C33.or_r (C33.beq_self _)))

theorem span_bridge33 (U : Fin 6 → Fin 6 → LocalAlgebraRank.Js2.F2)
    (hU : ∀ φ : Fin 6 → LocalAlgebraRank.Js2.F2, (∀ k, LocalAlgebraRank.Foundations.dot φ (U k) = 0) → ∀ i, φ i = 0) :
    ∀ f, C33.okF f = true → ∃ k, Nat.beq (C33.par f (enc (U k))) 0 = false := by
  intro f hf
  have hf64 : f < 64 := Nat.le_of_ble_eq_true (C33.and_r hf)
  have hf0 : f ≠ 0 := fun h => by
    have h1 := C33.and_l hf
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
    have hp := LocalAlgebraRank.Js2.beqB_sound (C33.allLT_sound 64 (C33.allLT_sound 64 chkPar33_ok f hf64) (enc (U k)) (enc_lt (U k)))
    rw [hp, dot_congr (fun _ => rfl) (decenc (U k))]
    exact isZ_of_ne hk

theorem plc_none_f2_33 (h : Plc (jTK LocalAlgebraRank.Js2.F2 3 3) (ev j0)) : False := by
  obtain ⟨U, V, Z1, Z2, k0, l0, hU0, hV0, hUb, hVb, hUV⟩ := h
  let P : C33.PN := ⟨fun k => enc (U k), fun k => enc (Z1 k), fun l => enc (V l), fun l => enc (Z2 l), k0, l0⟩
  have HP : C33.Place P :=
    { good :=
        { hc := fun k l => by
            obtain ⟨c, c', hcc⟩ := hUV k l
            show C33.sp2 (C33.mulN (enc (U k)) (enc (V l))) (enc (Z1 k)) (enc (Z2 l)) = true
            rw [← enc_mul33, enc_congr (x := bil (jTK LocalAlgebraRank.Js2.F2 3 3) (U k) (V l)) hcc]
            exact enc_lin33 c c' (Z1 k) (Z2 l)
          hu := span_bridge33 U hUb
          hv := span_bridge33 V hVb }
      bu := fun k => enc_lt (U k)
      bz := fun k => enc_lt (Z1 k)
      bv := fun l => enc_lt (V l)
      bd := fun l => enc_lt (Z2 l)
      hk0 := enc_unit hU0
      hl0 := enc_unit hV0 }
  exact C33.noPlace_of C33.certs33 C33.certs33_ok cov33_ok HP

theorem no11_f2_33 : ¬ LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK LocalAlgebraRank.Js2.F2 3 3)) 11 := fun h =>
  absurd (jsk_lower_bil (K := LocalAlgebraRank.Js2.F2) (s := 3) (k := 3) (Nat.le_succ 2) (Nat.le_refl 3) (Nat.le_refl 3) h) (by decide)

theorem no12_f2_33_bil : ¬ LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK LocalAlgebraRank.Js2.F2 3 3)) 12 := by
  intro ⟨u, v, w, hd⟩
  exact plc_none_f2_33 (lemma3 calg33 (rfl : 5 + 6 = 11) (Nat.le_refl 12) no11_f2_33 hd)

theorem f2_j33_no12 : ¬ LocalAlgebraRank.Js2.BilinRankLE (mulJK LocalAlgebraRank.Js2.F2 3 3) 12 := fun h =>
  no12_f2_33_bil ((rankK_iff 3 3 12).1 h)

theorem f2_j33_lower_bil {r : Nat} (h : LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK LocalAlgebraRank.Js2.F2 3 3)) r) : 13 ≤ r := by
  have h12 : 12 ≤ r := jsk_lower_bil (K := LocalAlgebraRank.Js2.F2) (s := 3) (k := 3) (Nat.le_succ 2) (Nat.le_refl 3) (Nat.le_refl 3) h
  cases Nat.eq_or_lt_of_le h12 with
  | inl e =>
    rw [← e] at h
    exact absurd h no12_f2_33_bil
  | inr hlt => exact hlt

theorem f2_j33_lower : ∀ r, LocalAlgebraRank.Js2.BilinRankLE (mulJK LocalAlgebraRank.Js2.F2 3 3) r → 13 ≤ r := fun _ h =>
  f2_j33_lower_bil ((rankK_iff 3 3 _).1 h)

end LocalAlgebraRank.Jsk
