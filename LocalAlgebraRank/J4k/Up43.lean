import LocalAlgebraRank.J4k.Mul43

/-!
# `LocalAlgebraRank.J4k.Up43`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 0
set_option synthInstance.maxSize 8192

namespace LocalAlgebraRank.J4k.G43
open LocalAlgebraRank.Foundations LocalAlgebraRank.J4k

structure Prm (K : Type) where
  a0 : K
  a1 : K
  a2 : K
  b0 : K
  b1 : K
  m0 : K
  m1 : K
  m2 : K
  nu : K

section
variable {K : Type} [LocalAlgebraRank.Js2.Field' K]

structure Good (p : Prm K) : Prop where
  h2 : (2 : K) ≠ 0
  d0 : (p.a0 - p.b0) ≠ 0
  d1 : (p.a0 - p.b1) ≠ 0
  d2 : (p.m0) ≠ 0
  d3 : (p.m1) ≠ 0
  d4 : (p.m2) ≠ 0
  d5 : (p.a1 - p.b0) ≠ 0
  d6 : (p.a1 - p.b1) ≠ 0
  d7 : (p.a2 - p.b0) ≠ 0
  d8 : (p.a2 - p.b1) ≠ 0
  d9 : (p.nu) ≠ 0
  d10 : (-(p.m0 * p.m0) + p.m0 * p.nu) ≠ 0
  d11 : (-(p.m1 * p.m1) + p.m1 * p.nu) ≠ 0
  d12 : (-(p.m2 * p.m2) + p.m2 * p.nu) ≠ 0
  d13 : (-(p.a0) + p.a1) ≠ 0
  d14 : (-(p.a0) + p.a2) ≠ 0
  d15 : (-(p.a1) + p.a2) ≠ 0
  d16 : (-(p.b0) + p.b1) ≠ 0
  d17 : (-(p.m0) + p.m1) ≠ 0
  d18 : (-(p.m0) + p.m2) ≠ 0
  d19 : (-(p.m1) + p.m2) ≠ 0

def u0 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then (1) else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    0

def u1 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2) else
    if l.val = 2 then (p.a0) else
    if l.val = 3 then (p.a0 * p.a0) else
    if l.val = 4 then (p.a0) else
    if l.val = 5 then (p.a0 * p.a0) else
    (p.a0 * p.a0 * p.a0)

def u2 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2) else
    if l.val = 2 then (p.a1) else
    if l.val = 3 then (p.a1 * p.a1) else
    if l.val = 4 then (p.a1) else
    if l.val = 5 then (p.a1 * p.a1) else
    (p.a1 * p.a1 * p.a1)

def u3 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2) else
    if l.val = 2 then (p.a2) else
    if l.val = 3 then (p.a2 * p.a2) else
    if l.val = 4 then (p.a2) else
    if l.val = 5 then (p.a2 * p.a2) else
    (p.a2 * p.a2 * p.a2)

def u4 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    (1)

def u5 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.nu) else
    if l.val = 4 then (-(1)) else
    if l.val = 5 then (-(p.nu)) else
    (-(p.nu * p.nu))

def u6 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then (1) else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    0

def z1_0 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then (1) else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    0

def z1_1 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.a0) else
    if l.val = 4 then (1) else
    if l.val = 5 then (p.a0) else
    (p.a0 * p.a0)

def z1_2 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.a1) else
    if l.val = 4 then (1) else
    if l.val = 5 then (p.a1) else
    (p.a1 * p.a1)

def z1_3 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.a2) else
    if l.val = 4 then (1) else
    if l.val = 5 then (p.a2) else
    (p.a2 * p.a2)

def z1_4 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    (1)

def z1_5 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2) else
    if l.val = 2 then (p.nu) else
    if l.val = 3 then (p.nu * p.nu) else
    if l.val = 4 then (-(p.nu)) else
    if l.val = 5 then (-(p.nu * p.nu)) else
    (-(p.nu * p.nu * p.nu))

def z1_6 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then (1) else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    0

def v0 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then (1) else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    0

def v1 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.b0) else
    if l.val = 4 then (1) else
    if l.val = 5 then (p.b0) else
    (p.b0 * p.b0)

def v2 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.b1) else
    if l.val = 4 then (1) else
    if l.val = 5 then (p.b1) else
    (p.b1 * p.b1)

def v3 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    (1)

def v4 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then (2) else
    if l.val = 1 then (2 * p.m0) else
    if l.val = 2 then (p.m0 * p.m0) else
    if l.val = 3 then (p.m0 * p.m0 * p.m0) else
    if l.val = 4 then (-(p.m0 * p.m0)) else
    if l.val = 5 then (-(p.m0 * p.m0 * p.m0)) else
    (-(p.m0 * p.m0 * p.m0 * p.m0))

def v5 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then (2) else
    if l.val = 1 then (2 * p.m1) else
    if l.val = 2 then (p.m1 * p.m1) else
    if l.val = 3 then (p.m1 * p.m1 * p.m1) else
    if l.val = 4 then (-(p.m1 * p.m1)) else
    if l.val = 5 then (-(p.m1 * p.m1 * p.m1)) else
    (-(p.m1 * p.m1 * p.m1 * p.m1))

def v6 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then (2) else
    if l.val = 1 then (2 * p.m2) else
    if l.val = 2 then (p.m2 * p.m2) else
    if l.val = 3 then (p.m2 * p.m2 * p.m2) else
    if l.val = 4 then (-(p.m2 * p.m2)) else
    if l.val = 5 then (-(p.m2 * p.m2 * p.m2)) else
    (-(p.m2 * p.m2 * p.m2 * p.m2))

def z2_0 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (1) else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    0

def z2_1 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.b0) else
    if l.val = 4 then (1) else
    if l.val = 5 then (p.b0) else
    (p.b0 * p.b0)

def z2_2 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.b1) else
    if l.val = 4 then (1) else
    if l.val = 5 then (p.b1) else
    (p.b1 * p.b1)

def z2_3 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    (1)

def z2_4 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2 * p.m0) else
    if l.val = 2 then (p.m0 * p.m0) else
    if l.val = 3 then (p.m0 * p.m0 * p.m0) else
    if l.val = 4 then (-(p.m0 * p.m0)) else
    if l.val = 5 then (-(p.m0 * p.m0 * p.m0)) else
    (-(p.m0 * p.m0 * p.m0 * p.m0))

def z2_5 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2 * p.m1) else
    if l.val = 2 then (p.m1 * p.m1) else
    if l.val = 3 then (p.m1 * p.m1 * p.m1) else
    if l.val = 4 then (-(p.m1 * p.m1)) else
    if l.val = 5 then (-(p.m1 * p.m1 * p.m1)) else
    (-(p.m1 * p.m1 * p.m1 * p.m1))

def z2_6 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2 * p.m2) else
    if l.val = 2 then (p.m2 * p.m2) else
    if l.val = 3 then (p.m2 * p.m2 * p.m2) else
    if l.val = 4 then (-(p.m2 * p.m2)) else
    if l.val = 5 then (-(p.m2 * p.m2 * p.m2)) else
    (-(p.m2 * p.m2 * p.m2 * p.m2))

def UU (p : Prm K) : Fin 7 → Fin 7 → K := fun i =>
    if i.val = 0 then u0 p else
    if i.val = 1 then u1 p else
    if i.val = 2 then u2 p else
    if i.val = 3 then u3 p else
    if i.val = 4 then u4 p else
    if i.val = 5 then u5 p else
    u6 p

def ZA (p : Prm K) : Fin 7 → Fin 7 → K := fun i =>
    if i.val = 0 then z1_0 p else
    if i.val = 1 then z1_1 p else
    if i.val = 2 then z1_2 p else
    if i.val = 3 then z1_3 p else
    if i.val = 4 then z1_4 p else
    if i.val = 5 then z1_5 p else
    z1_6 p

def VV (p : Prm K) : Fin 7 → Fin 7 → K := fun i =>
    if i.val = 0 then v0 p else
    if i.val = 1 then v1 p else
    if i.val = 2 then v2 p else
    if i.val = 3 then v3 p else
    if i.val = 4 then v4 p else
    if i.val = 5 then v5 p else
    v6 p

def ZB (p : Prm K) : Fin 7 → Fin 7 → K := fun i =>
    if i.val = 0 then z2_0 p else
    if i.val = 1 then z2_1 p else
    if i.val = 2 then z2_2 p else
    if i.val = 3 then z2_3 p else
    if i.val = 4 then z2_4 p else
    if i.val = 5 then z2_5 p else
    z2_6 p

def su_g01 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.a0 + p.a1) else
    if l.val = 4 then (1) else
    if l.val = 5 then (p.a0 + p.a1) else
    0

theorem spu_g01 (p : Prm K) (g : Good p) : InSp (UU p) (su_g01 p) :=
  insp6 (insp_basis (UU p) ⟨2, by decide⟩) (insp_basis (UU p) ⟨1, by decide⟩) (insp_basis (UU p) ⟨4, by decide⟩) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(1)) (p.a0 * p.a0 * p.a0 - p.a1 * p.a1 * p.a1) 0 0 0 g.d13
    (fin7_all
      (by show (-(p.a0) + p.a1) * 0 = (1) * 0 + (-(1)) * 0 + (p.a0 * p.a0 * p.a0 - p.a1 * p.a1 * p.a1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.a0) + p.a1) * 0 = (1) * (2) + (-(1)) * (2) + (p.a0 * p.a0 * p.a0 - p.a1 * p.a1 * p.a1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.a0) + p.a1) * (1) = (1) * (p.a1) + (-(1)) * (p.a0) + (p.a0 * p.a0 * p.a0 - p.a1 * p.a1 * p.a1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.a0) + p.a1) * (p.a0 + p.a1) = (1) * (p.a1 * p.a1) + (-(1)) * (p.a0 * p.a0) + (p.a0 * p.a0 * p.a0 - p.a1 * p.a1 * p.a1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.a0) + p.a1) * (1) = (1) * (p.a1) + (-(1)) * (p.a0) + (p.a0 * p.a0 * p.a0 - p.a1 * p.a1 * p.a1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.a0) + p.a1) * (p.a0 + p.a1) = (1) * (p.a1 * p.a1) + (-(1)) * (p.a0 * p.a0) + (p.a0 * p.a0 * p.a0 - p.a1 * p.a1 * p.a1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.a0) + p.a1) * 0 = (1) * (p.a1 * p.a1 * p.a1) + (-(1)) * (p.a0 * p.a0 * p.a0) + (p.a0 * p.a0 * p.a0 - p.a1 * p.a1 * p.a1) * (1) + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_g02 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.a0 + p.a2) else
    if l.val = 4 then (1) else
    if l.val = 5 then (p.a0 + p.a2) else
    0

theorem spu_g02 (p : Prm K) (g : Good p) : InSp (UU p) (su_g02 p) :=
  insp6 (insp_basis (UU p) ⟨3, by decide⟩) (insp_basis (UU p) ⟨1, by decide⟩) (insp_basis (UU p) ⟨4, by decide⟩) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(1)) (p.a0 * p.a0 * p.a0 - p.a2 * p.a2 * p.a2) 0 0 0 g.d14
    (fin7_all
      (by show (-(p.a0) + p.a2) * 0 = (1) * 0 + (-(1)) * 0 + (p.a0 * p.a0 * p.a0 - p.a2 * p.a2 * p.a2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.a0) + p.a2) * 0 = (1) * (2) + (-(1)) * (2) + (p.a0 * p.a0 * p.a0 - p.a2 * p.a2 * p.a2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.a0) + p.a2) * (1) = (1) * (p.a2) + (-(1)) * (p.a0) + (p.a0 * p.a0 * p.a0 - p.a2 * p.a2 * p.a2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.a0) + p.a2) * (p.a0 + p.a2) = (1) * (p.a2 * p.a2) + (-(1)) * (p.a0 * p.a0) + (p.a0 * p.a0 * p.a0 - p.a2 * p.a2 * p.a2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.a0) + p.a2) * (1) = (1) * (p.a2) + (-(1)) * (p.a0) + (p.a0 * p.a0 * p.a0 - p.a2 * p.a2 * p.a2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.a0) + p.a2) * (p.a0 + p.a2) = (1) * (p.a2 * p.a2) + (-(1)) * (p.a0 * p.a0) + (p.a0 * p.a0 * p.a0 - p.a2 * p.a2 * p.a2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.a0) + p.a2) * 0 = (1) * (p.a2 * p.a2 * p.a2) + (-(1)) * (p.a0 * p.a0 * p.a0) + (p.a0 * p.a0 * p.a0 - p.a2 * p.a2 * p.a2) * (1) + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_B1 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then (1) else
    if l.val = 4 then 0 else
    if l.val = 5 then (1) else
    0

theorem spu_B1 (p : Prm K) (g : Good p) : InSp (UU p) (su_B1 p) :=
  insp6 (spu_g02 p g) (spu_g01 p g) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(1)) 0 0 0 0 g.d15
    (fin7_all
      (by show (-(p.a1) + p.a2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.a1) + p.a2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.a1) + p.a2) * 0 = (1) * (1) + (-(1)) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.a1) + p.a2) * (1) = (1) * (p.a0 + p.a2) + (-(1)) * (p.a0 + p.a1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.a1) + p.a2) * 0 = (1) * (1) + (-(1)) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.a1) + p.a2) * (1) = (1) * (p.a0 + p.a2) + (-(1)) * (p.a0 + p.a1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.a1) + p.a2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_B0 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then 0 else
    if l.val = 4 then (1) else
    if l.val = 5 then 0 else
    0

theorem spu_B0 (p : Prm K) (g : Good p) : InSp (UU p) (su_B0 p) :=
  insp6 (spu_g01 p g) (spu_B1 p g) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(p.a0) - p.a1) 0 0 0 0 one_ne'
    (fin7_all
      (by show (1) * 0 = (1) * 0 + (-(p.a0) - p.a1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.a0) - p.a1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (1) * (1) + (-(p.a0) - p.a1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (p.a0 + p.a1) + (-(p.a0) - p.a1) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (1) * (1) + (-(p.a0) - p.a1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (p.a0 + p.a1) + (-(p.a0) - p.a1) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.a0) - p.a1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_X2 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2) else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    0

theorem spu_X2 (p : Prm K) (g : Good p) : InSp (UU p) (su_X2 p) :=
  insp6 (insp_basis (UU p) ⟨1, by decide⟩) (spu_B0 p g) (spu_B1 p g) (insp_basis (UU p) ⟨4, by decide⟩) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(p.a0)) (-(p.a0 * p.a0)) (-(p.a0 * p.a0 * p.a0)) 0 0 one_ne'
    (fin7_all
      (by show (1) * 0 = (1) * 0 + (-(p.a0)) * 0 + (-(p.a0 * p.a0)) * 0 + (-(p.a0 * p.a0 * p.a0)) * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (2) = (1) * (2) + (-(p.a0)) * 0 + (-(p.a0 * p.a0)) * 0 + (-(p.a0 * p.a0 * p.a0)) * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (p.a0) + (-(p.a0)) * (1) + (-(p.a0 * p.a0)) * 0 + (-(p.a0 * p.a0 * p.a0)) * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (p.a0 * p.a0) + (-(p.a0)) * 0 + (-(p.a0 * p.a0)) * (1) + (-(p.a0 * p.a0 * p.a0)) * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (p.a0) + (-(p.a0)) * (1) + (-(p.a0 * p.a0)) * 0 + (-(p.a0 * p.a0 * p.a0)) * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (p.a0 * p.a0) + (-(p.a0)) * 0 + (-(p.a0 * p.a0)) * (1) + (-(p.a0 * p.a0 * p.a0)) * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (p.a0 * p.a0 * p.a0) + (-(p.a0)) * 0 + (-(p.a0 * p.a0)) * 0 + (-(p.a0 * p.a0 * p.a0)) * (1) + 0 * 0 + 0 * 0
          ring))

def su_e1 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (1) else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    0

theorem spu_e1 (p : Prm K) (g : Good p) : InSp (UU p) (su_e1 p) :=
  insp6 (spu_X2 p g) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) 0 0 0 0 0 g.h2
    (fin7_all
      (by show (2) * 0 = (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * (1) = (1) * (2) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_e5 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then (1) else
    0

theorem spu_e5 (p : Prm K) (g : Good p) : InSp (UU p) (su_e5 p) :=
  insp6 (spu_B1 p g) (insp_basis (UU p) ⟨6, by decide⟩) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(1)) 0 0 0 0 one_ne'
    (fin7_all
      (by show (1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (1) + (-(1)) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (1) * (1) + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_C1 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then 0 else
    if l.val = 4 then (-(1)) else
    if l.val = 5 then 0 else
    0

theorem spu_C1 (p : Prm K) (g : Good p) : InSp (UU p) (su_C1 p) :=
  insp6 (insp_basis (UU p) ⟨5, by decide⟩) (insp_basis (UU p) ⟨6, by decide⟩) (spu_e5 p g) (insp_basis (UU p) ⟨4, by decide⟩) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(p.nu)) (p.nu) (p.nu * p.nu) 0 0 one_ne'
    (fin7_all
      (by show (1) * 0 = (1) * 0 + (-(p.nu)) * 0 + (p.nu) * 0 + (p.nu * p.nu) * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.nu)) * 0 + (p.nu) * 0 + (p.nu * p.nu) * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (1) * (1) + (-(p.nu)) * 0 + (p.nu) * 0 + (p.nu * p.nu) * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (p.nu) + (-(p.nu)) * (1) + (p.nu) * 0 + (p.nu * p.nu) * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (-(1)) = (1) * (-(1)) + (-(p.nu)) * 0 + (p.nu) * 0 + (p.nu * p.nu) * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (-(p.nu)) + (-(p.nu)) * 0 + (p.nu) * (1) + (p.nu * p.nu) * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (-(p.nu * p.nu)) + (-(p.nu)) * 0 + (p.nu) * 0 + (p.nu * p.nu) * (1) + 0 * 0 + 0 * 0
          ring))

def su_e2 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    0

theorem spu_e2 (p : Prm K) (g : Good p) : InSp (UU p) (su_e2 p) :=
  insp6 (spu_B0 p g) (spu_C1 p g) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (1) 0 0 0 0 g.h2
    (fin7_all
      (by show (2) * 0 = (1) * 0 + (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * (1) = (1) * (1) + (1) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * (1) + (1) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_e4 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then (1) else
    if l.val = 5 then 0 else
    0

theorem spu_e4 (p : Prm K) (g : Good p) : InSp (UU p) (su_e4 p) :=
  insp6 (spu_B0 p g) (spu_C1 p g) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(1)) 0 0 0 0 g.h2
    (fin7_all
      (by show (2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * (1) + (-(1)) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * (1) = (1) * (1) + (-(1)) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

theorem spanU (p : Prm K) (g : Good p) : ∀ kk, InSp (UU p) (ev kk) :=
  fin7_all
    (insp_congr (z' := UU p ⟨0, by decide⟩) (fin7_all rfl rfl rfl rfl rfl rfl rfl) (insp_basis (UU p) ⟨0, by decide⟩))
    (insp_congr (z' := su_e1 p) (fin7_all rfl rfl rfl rfl rfl rfl rfl) (spu_e1 p g))
    (insp_congr (z' := su_e2 p) (fin7_all rfl rfl rfl rfl rfl rfl rfl) (spu_e2 p g))
    (insp_congr (z' := UU p ⟨6, by decide⟩) (fin7_all rfl rfl rfl rfl rfl rfl rfl) (insp_basis (UU p) ⟨6, by decide⟩))
    (insp_congr (z' := su_e4 p) (fin7_all rfl rfl rfl rfl rfl rfl rfl) (spu_e4 p g))
    (insp_congr (z' := su_e5 p) (fin7_all rfl rfl rfl rfl rfl rfl rfl) (spu_e5 p g))
    (insp_congr (z' := UU p ⟨4, by decide⟩) (fin7_all rfl rfl rfl rfl rfl rfl rfl) (insp_basis (UU p) ⟨4, by decide⟩))

def sv_B1 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then (1) else
    if l.val = 4 then 0 else
    if l.val = 5 then (1) else
    0

theorem spv_B1 (p : Prm K) (g : Good p) : InSp (VV p) (sv_B1 p) :=
  insp6 (insp_basis (VV p) ⟨2, by decide⟩) (insp_basis (VV p) ⟨1, by decide⟩) (insp_basis (VV p) ⟨3, by decide⟩) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(1)) (p.b0 * p.b0 - p.b1 * p.b1) 0 0 0 g.d16
    (fin7_all
      (by show (-(p.b0) + p.b1) * 0 = (1) * 0 + (-(1)) * 0 + (p.b0 * p.b0 - p.b1 * p.b1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.b0) + p.b1) * 0 = (1) * 0 + (-(1)) * 0 + (p.b0 * p.b0 - p.b1 * p.b1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.b0) + p.b1) * 0 = (1) * (1) + (-(1)) * (1) + (p.b0 * p.b0 - p.b1 * p.b1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.b0) + p.b1) * (1) = (1) * (p.b1) + (-(1)) * (p.b0) + (p.b0 * p.b0 - p.b1 * p.b1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.b0) + p.b1) * 0 = (1) * (1) + (-(1)) * (1) + (p.b0 * p.b0 - p.b1 * p.b1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.b0) + p.b1) * (1) = (1) * (p.b1) + (-(1)) * (p.b0) + (p.b0 * p.b0 - p.b1 * p.b1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.b0) + p.b1) * 0 = (1) * (p.b1 * p.b1) + (-(1)) * (p.b0 * p.b0) + (p.b0 * p.b0 - p.b1 * p.b1) * (1) + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_B0 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then 0 else
    if l.val = 4 then (1) else
    if l.val = 5 then 0 else
    0

theorem spv_B0 (p : Prm K) (g : Good p) : InSp (VV p) (sv_B0 p) :=
  insp6 (insp_basis (VV p) ⟨1, by decide⟩) (spv_B1 p g) (insp_basis (VV p) ⟨3, by decide⟩) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(p.b0)) (-(p.b0 * p.b0)) 0 0 0 one_ne'
    (fin7_all
      (by show (1) * 0 = (1) * 0 + (-(p.b0)) * 0 + (-(p.b0 * p.b0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.b0)) * 0 + (-(p.b0 * p.b0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (1) * (1) + (-(p.b0)) * 0 + (-(p.b0 * p.b0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (p.b0) + (-(p.b0)) * (1) + (-(p.b0 * p.b0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (1) * (1) + (-(p.b0)) * 0 + (-(p.b0 * p.b0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (p.b0) + (-(p.b0)) * (1) + (-(p.b0 * p.b0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (p.b0 * p.b0) + (-(p.b0)) * 0 + (-(p.b0 * p.b0)) * (1) + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_h0 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2) else
    if l.val = 2 then (p.m0) else
    if l.val = 3 then (p.m0 * p.m0) else
    if l.val = 4 then (-(p.m0)) else
    if l.val = 5 then (-(p.m0 * p.m0)) else
    0

theorem spv_h0 (p : Prm K) (g : Good p) : InSp (VV p) (sv_h0 p) :=
  insp6 (insp_basis (VV p) ⟨4, by decide⟩) (insp_basis (VV p) ⟨0, by decide⟩) (insp_basis (VV p) ⟨3, by decide⟩) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(2)) (p.m0 * p.m0 * p.m0 * p.m0) 0 0 0 g.d2
    (fin7_all
      (by show (p.m0) * 0 = (1) * (2) + (-(2)) * (1) + (p.m0 * p.m0 * p.m0 * p.m0) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (p.m0) * (2) = (1) * (2 * p.m0) + (-(2)) * 0 + (p.m0 * p.m0 * p.m0 * p.m0) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (p.m0) * (p.m0) = (1) * (p.m0 * p.m0) + (-(2)) * 0 + (p.m0 * p.m0 * p.m0 * p.m0) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (p.m0) * (p.m0 * p.m0) = (1) * (p.m0 * p.m0 * p.m0) + (-(2)) * 0 + (p.m0 * p.m0 * p.m0 * p.m0) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (p.m0) * (-(p.m0)) = (1) * (-(p.m0 * p.m0)) + (-(2)) * 0 + (p.m0 * p.m0 * p.m0 * p.m0) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (p.m0) * (-(p.m0 * p.m0)) = (1) * (-(p.m0 * p.m0 * p.m0)) + (-(2)) * 0 + (p.m0 * p.m0 * p.m0 * p.m0) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (p.m0) * 0 = (1) * (-(p.m0 * p.m0 * p.m0 * p.m0)) + (-(2)) * 0 + (p.m0 * p.m0 * p.m0 * p.m0) * (1) + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_h1 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2) else
    if l.val = 2 then (p.m1) else
    if l.val = 3 then (p.m1 * p.m1) else
    if l.val = 4 then (-(p.m1)) else
    if l.val = 5 then (-(p.m1 * p.m1)) else
    0

theorem spv_h1 (p : Prm K) (g : Good p) : InSp (VV p) (sv_h1 p) :=
  insp6 (insp_basis (VV p) ⟨5, by decide⟩) (insp_basis (VV p) ⟨0, by decide⟩) (insp_basis (VV p) ⟨3, by decide⟩) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(2)) (p.m1 * p.m1 * p.m1 * p.m1) 0 0 0 g.d3
    (fin7_all
      (by show (p.m1) * 0 = (1) * (2) + (-(2)) * (1) + (p.m1 * p.m1 * p.m1 * p.m1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (p.m1) * (2) = (1) * (2 * p.m1) + (-(2)) * 0 + (p.m1 * p.m1 * p.m1 * p.m1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (p.m1) * (p.m1) = (1) * (p.m1 * p.m1) + (-(2)) * 0 + (p.m1 * p.m1 * p.m1 * p.m1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (p.m1) * (p.m1 * p.m1) = (1) * (p.m1 * p.m1 * p.m1) + (-(2)) * 0 + (p.m1 * p.m1 * p.m1 * p.m1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (p.m1) * (-(p.m1)) = (1) * (-(p.m1 * p.m1)) + (-(2)) * 0 + (p.m1 * p.m1 * p.m1 * p.m1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (p.m1) * (-(p.m1 * p.m1)) = (1) * (-(p.m1 * p.m1 * p.m1)) + (-(2)) * 0 + (p.m1 * p.m1 * p.m1 * p.m1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (p.m1) * 0 = (1) * (-(p.m1 * p.m1 * p.m1 * p.m1)) + (-(2)) * 0 + (p.m1 * p.m1 * p.m1 * p.m1) * (1) + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_h2 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2) else
    if l.val = 2 then (p.m2) else
    if l.val = 3 then (p.m2 * p.m2) else
    if l.val = 4 then (-(p.m2)) else
    if l.val = 5 then (-(p.m2 * p.m2)) else
    0

theorem spv_h2 (p : Prm K) (g : Good p) : InSp (VV p) (sv_h2 p) :=
  insp6 (insp_basis (VV p) ⟨6, by decide⟩) (insp_basis (VV p) ⟨0, by decide⟩) (insp_basis (VV p) ⟨3, by decide⟩) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(2)) (p.m2 * p.m2 * p.m2 * p.m2) 0 0 0 g.d4
    (fin7_all
      (by show (p.m2) * 0 = (1) * (2) + (-(2)) * (1) + (p.m2 * p.m2 * p.m2 * p.m2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (p.m2) * (2) = (1) * (2 * p.m2) + (-(2)) * 0 + (p.m2 * p.m2 * p.m2 * p.m2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (p.m2) * (p.m2) = (1) * (p.m2 * p.m2) + (-(2)) * 0 + (p.m2 * p.m2 * p.m2 * p.m2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (p.m2) * (p.m2 * p.m2) = (1) * (p.m2 * p.m2 * p.m2) + (-(2)) * 0 + (p.m2 * p.m2 * p.m2 * p.m2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (p.m2) * (-(p.m2)) = (1) * (-(p.m2 * p.m2)) + (-(2)) * 0 + (p.m2 * p.m2 * p.m2 * p.m2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (p.m2) * (-(p.m2 * p.m2)) = (1) * (-(p.m2 * p.m2 * p.m2)) + (-(2)) * 0 + (p.m2 * p.m2 * p.m2 * p.m2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (p.m2) * 0 = (1) * (-(p.m2 * p.m2 * p.m2 * p.m2)) + (-(2)) * 0 + (p.m2 * p.m2 * p.m2 * p.m2) * (1) + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_gq01 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.m0 + p.m1) else
    if l.val = 4 then (-(1)) else
    if l.val = 5 then (-(p.m0) - p.m1) else
    0

theorem spv_gq01 (p : Prm K) (g : Good p) : InSp (VV p) (sv_gq01 p) :=
  insp6 (spv_h1 p g) (spv_h0 p g) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(1)) 0 0 0 0 g.d17
    (fin7_all
      (by show (-(p.m0) + p.m1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m1) * 0 = (1) * (2) + (-(1)) * (2) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m1) * (1) = (1) * (p.m1) + (-(1)) * (p.m0) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m1) * (p.m0 + p.m1) = (1) * (p.m1 * p.m1) + (-(1)) * (p.m0 * p.m0) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m1) * (-(1)) = (1) * (-(p.m1)) + (-(1)) * (-(p.m0)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m1) * (-(p.m0) - p.m1) = (1) * (-(p.m1 * p.m1)) + (-(1)) * (-(p.m0 * p.m0)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_gq02 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.m0 + p.m2) else
    if l.val = 4 then (-(1)) else
    if l.val = 5 then (-(p.m0) - p.m2) else
    0

theorem spv_gq02 (p : Prm K) (g : Good p) : InSp (VV p) (sv_gq02 p) :=
  insp6 (spv_h2 p g) (spv_h0 p g) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(1)) 0 0 0 0 g.d18
    (fin7_all
      (by show (-(p.m0) + p.m2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m2) * 0 = (1) * (2) + (-(1)) * (2) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m2) * (1) = (1) * (p.m2) + (-(1)) * (p.m0) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m2) * (p.m0 + p.m2) = (1) * (p.m2 * p.m2) + (-(1)) * (p.m0 * p.m0) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m2) * (-(1)) = (1) * (-(p.m2)) + (-(1)) * (-(p.m0)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m2) * (-(p.m0) - p.m2) = (1) * (-(p.m2 * p.m2)) + (-(1)) * (-(p.m0 * p.m0)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_Q2 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then (1) else
    if l.val = 4 then 0 else
    if l.val = 5 then (-(1)) else
    0

theorem spv_Q2 (p : Prm K) (g : Good p) : InSp (VV p) (sv_Q2 p) :=
  insp6 (spv_gq02 p g) (spv_gq01 p g) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(1)) 0 0 0 0 g.d19
    (fin7_all
      (by show (-(p.m1) + p.m2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m1) + p.m2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m1) + p.m2) * 0 = (1) * (1) + (-(1)) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m1) + p.m2) * (1) = (1) * (p.m0 + p.m2) + (-(1)) * (p.m0 + p.m1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m1) + p.m2) * 0 = (1) * (-(1)) + (-(1)) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m1) + p.m2) * (-(1)) = (1) * (-(p.m0) - p.m2) + (-(1)) * (-(p.m0) - p.m1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m1) + p.m2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_Q1 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then 0 else
    if l.val = 4 then (-(1)) else
    if l.val = 5 then 0 else
    0

theorem spv_Q1 (p : Prm K) (g : Good p) : InSp (VV p) (sv_Q1 p) :=
  insp6 (spv_gq01 p g) (spv_Q2 p g) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(p.m0) - p.m1) 0 0 0 0 one_ne'
    (fin7_all
      (by show (1) * 0 = (1) * 0 + (-(p.m0) - p.m1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.m0) - p.m1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (1) * (1) + (-(p.m0) - p.m1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (p.m0 + p.m1) + (-(p.m0) - p.m1) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (-(1)) = (1) * (-(1)) + (-(p.m0) - p.m1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (-(p.m0) - p.m1) + (-(p.m0) - p.m1) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.m0) - p.m1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_Q0 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2) else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    0

theorem spv_Q0 (p : Prm K) (g : Good p) : InSp (VV p) (sv_Q0 p) :=
  insp6 (spv_h0 p g) (spv_Q1 p g) (spv_Q2 p g) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(p.m0)) (-(p.m0 * p.m0)) 0 0 0 one_ne'
    (fin7_all
      (by show (1) * 0 = (1) * 0 + (-(p.m0)) * 0 + (-(p.m0 * p.m0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (2) = (1) * (2) + (-(p.m0)) * 0 + (-(p.m0 * p.m0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (p.m0) + (-(p.m0)) * (1) + (-(p.m0 * p.m0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (p.m0 * p.m0) + (-(p.m0)) * 0 + (-(p.m0 * p.m0)) * (1) + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (-(p.m0)) + (-(p.m0)) * (-(1)) + (-(p.m0 * p.m0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (-(p.m0 * p.m0)) + (-(p.m0)) * 0 + (-(p.m0 * p.m0)) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.m0)) * 0 + (-(p.m0 * p.m0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_e1 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (1) else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    0

theorem spv_e1 (p : Prm K) (g : Good p) : InSp (VV p) (sv_e1 p) :=
  insp6 (spv_Q0 p g) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) 0 0 0 0 0 g.h2
    (fin7_all
      (by show (2) * 0 = (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * (1) = (1) * (2) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_e2 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    0

theorem spv_e2 (p : Prm K) (g : Good p) : InSp (VV p) (sv_e2 p) :=
  insp6 (spv_B0 p g) (spv_Q1 p g) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (1) 0 0 0 0 g.h2
    (fin7_all
      (by show (2) * 0 = (1) * 0 + (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * (1) = (1) * (1) + (1) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * (1) + (1) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_e4 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then (1) else
    if l.val = 5 then 0 else
    0

theorem spv_e4 (p : Prm K) (g : Good p) : InSp (VV p) (sv_e4 p) :=
  insp6 (spv_B0 p g) (spv_Q1 p g) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(1)) 0 0 0 0 g.h2
    (fin7_all
      (by show (2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * (1) + (-(1)) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * (1) = (1) * (1) + (-(1)) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_e3 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then (1) else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    0

theorem spv_e3 (p : Prm K) (g : Good p) : InSp (VV p) (sv_e3 p) :=
  insp6 (spv_B1 p g) (spv_Q2 p g) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (1) 0 0 0 0 g.h2
    (fin7_all
      (by show (2) * 0 = (1) * 0 + (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * (1) = (1) * (1) + (1) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * (1) + (1) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_e5 (p : Prm K) : Fin 7 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then (1) else
    0

theorem spv_e5 (p : Prm K) (g : Good p) : InSp (VV p) (sv_e5 p) :=
  insp6 (spv_B1 p g) (spv_Q2 p g) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(1)) 0 0 0 0 g.h2
    (fin7_all
      (by show (2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * (1) + (-(1)) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * (1) = (1) * (1) + (-(1)) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

theorem spanV (p : Prm K) (g : Good p) : ∀ kk, InSp (VV p) (ev kk) :=
  fin7_all
    (insp_congr (z' := VV p ⟨0, by decide⟩) (fin7_all rfl rfl rfl rfl rfl rfl rfl) (insp_basis (VV p) ⟨0, by decide⟩))
    (insp_congr (z' := sv_e1 p) (fin7_all rfl rfl rfl rfl rfl rfl rfl) (spv_e1 p g))
    (insp_congr (z' := sv_e2 p) (fin7_all rfl rfl rfl rfl rfl rfl rfl) (spv_e2 p g))
    (insp_congr (z' := sv_e3 p) (fin7_all rfl rfl rfl rfl rfl rfl rfl) (spv_e3 p g))
    (insp_congr (z' := sv_e4 p) (fin7_all rfl rfl rfl rfl rfl rfl rfl) (spv_e4 p g))
    (insp_congr (z' := sv_e5 p) (fin7_all rfl rfl rfl rfl rfl rfl rfl) (spv_e5 p g))
    (insp_congr (z' := VV p ⟨3, by decide⟩) (fin7_all rfl rfl rfl rfl rfl rfl rfl) (insp_basis (VV p) ⟨3, by decide⟩))

theorem pr_0_0 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨0, by decide⟩) (VV p ⟨0, by decide⟩) l = ab.1 * ZA p ⟨0, by decide⟩ l + ab.2 * ZB p ⟨0, by decide⟩ l :=
  incl_of_scaled (a := (1)) (b := 0) m43 one_ne'
    (fin7_all
      (by show (1) * ((1) * (1)) = (1) * (1) + 0 * 0
          ring)
      (by show (1) * ((1) * 0 + 0 * (1)) = (1) * 0 + 0 * (1)
          ring)
      (by show (1) * ((1) * 0 + 0 * 0 + 0 * (1)) = (1) * 0 + 0 * 0
          ring)
      (by show (1) * ((1) * 0 + 0 * 0 + 0 * 0 + 0 * (1)) = (1) * 0 + 0 * 0
          ring)
      (by show (1) * ((1) * 0 + 0 * (1)) = (1) * 0 + 0 * 0
          ring)
      (by show (1) * ((1) * 0 + 0 * 0 + 0 * 0 + 0 * (1)) = (1) * 0 + 0 * 0
          ring)
      (by show (1) * ((1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * (1)) = (1) * 0 + 0 * 0
          ring))

theorem pr_0_1 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨0, by decide⟩) (VV p ⟨1, by decide⟩) l = ab.1 * ZA p ⟨0, by decide⟩ l + ab.2 * ZB p ⟨1, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := (1)) m43 one_ne'
    (fin7_all
      (by show (1) * ((1) * 0) = 0 * (1) + (1) * 0
          ring)
      (by show (1) * ((1) * 0 + 0 * 0) = 0 * 0 + (1) * 0
          ring)
      (by show (1) * ((1) * (1) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (1)
          ring)
      (by show (1) * ((1) * (p.b0) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (p.b0)
          ring)
      (by show (1) * ((1) * (1) + 0 * 0) = 0 * 0 + (1) * (1)
          ring)
      (by show (1) * ((1) * (p.b0) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (p.b0)
          ring)
      (by show (1) * ((1) * (p.b0 * p.b0) + 0 * (p.b0) + 0 * (1) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (p.b0 * p.b0)
          ring))

theorem pr_0_2 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨0, by decide⟩) (VV p ⟨2, by decide⟩) l = ab.1 * ZA p ⟨0, by decide⟩ l + ab.2 * ZB p ⟨2, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := (1)) m43 one_ne'
    (fin7_all
      (by show (1) * ((1) * 0) = 0 * (1) + (1) * 0
          ring)
      (by show (1) * ((1) * 0 + 0 * 0) = 0 * 0 + (1) * 0
          ring)
      (by show (1) * ((1) * (1) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (1)
          ring)
      (by show (1) * ((1) * (p.b1) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (p.b1)
          ring)
      (by show (1) * ((1) * (1) + 0 * 0) = 0 * 0 + (1) * (1)
          ring)
      (by show (1) * ((1) * (p.b1) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (p.b1)
          ring)
      (by show (1) * ((1) * (p.b1 * p.b1) + 0 * (p.b1) + 0 * (1) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (p.b1 * p.b1)
          ring))

theorem pr_0_3 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨0, by decide⟩) (VV p ⟨3, by decide⟩) l = ab.1 * ZA p ⟨0, by decide⟩ l + ab.2 * ZB p ⟨3, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := (1)) m43 one_ne'
    (fin7_all
      (by show (1) * ((1) * 0) = 0 * (1) + (1) * 0
          ring)
      (by show (1) * ((1) * 0 + 0 * 0) = 0 * 0 + (1) * 0
          ring)
      (by show (1) * ((1) * 0 + 0 * 0 + 0 * 0) = 0 * 0 + (1) * 0
          ring)
      (by show (1) * ((1) * 0 + 0 * 0 + 0 * 0 + 0 * 0) = 0 * 0 + (1) * 0
          ring)
      (by show (1) * ((1) * 0 + 0 * 0) = 0 * 0 + (1) * 0
          ring)
      (by show (1) * ((1) * 0 + 0 * 0 + 0 * 0 + 0 * 0) = 0 * 0 + (1) * 0
          ring)
      (by show (1) * ((1) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (1)
          ring))

theorem pr_0_4 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨0, by decide⟩) (VV p ⟨4, by decide⟩) l = ab.1 * ZA p ⟨0, by decide⟩ l + ab.2 * ZB p ⟨4, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (1)) m43 one_ne'
    (fin7_all
      (by show (1) * ((1) * (2)) = (2) * (1) + (1) * 0
          ring)
      (by show (1) * ((1) * (2 * p.m0) + 0 * (2)) = (2) * 0 + (1) * (2 * p.m0)
          ring)
      (by show (1) * ((1) * (p.m0 * p.m0) + 0 * (2 * p.m0) + 0 * (2)) = (2) * 0 + (1) * (p.m0 * p.m0)
          ring)
      (by show (1) * ((1) * (p.m0 * p.m0 * p.m0) + 0 * (p.m0 * p.m0) + 0 * (2 * p.m0) + 0 * (2)) = (2) * 0 + (1) * (p.m0 * p.m0 * p.m0)
          ring)
      (by show (1) * ((1) * (-(p.m0 * p.m0)) + 0 * (2)) = (2) * 0 + (1) * (-(p.m0 * p.m0))
          ring)
      (by show (1) * ((1) * (-(p.m0 * p.m0 * p.m0)) + 0 * (-(p.m0 * p.m0)) + 0 * (2 * p.m0) + 0 * (2)) = (2) * 0 + (1) * (-(p.m0 * p.m0 * p.m0))
          ring)
      (by show (1) * ((1) * (-(p.m0 * p.m0 * p.m0 * p.m0)) + 0 * (-(p.m0 * p.m0 * p.m0)) + 0 * (-(p.m0 * p.m0)) + 0 * (p.m0 * p.m0) + 0 * (2 * p.m0) + 0 * (2)) = (2) * 0 + (1) * (-(p.m0 * p.m0 * p.m0 * p.m0))
          ring))

theorem pr_0_5 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨0, by decide⟩) (VV p ⟨5, by decide⟩) l = ab.1 * ZA p ⟨0, by decide⟩ l + ab.2 * ZB p ⟨5, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (1)) m43 one_ne'
    (fin7_all
      (by show (1) * ((1) * (2)) = (2) * (1) + (1) * 0
          ring)
      (by show (1) * ((1) * (2 * p.m1) + 0 * (2)) = (2) * 0 + (1) * (2 * p.m1)
          ring)
      (by show (1) * ((1) * (p.m1 * p.m1) + 0 * (2 * p.m1) + 0 * (2)) = (2) * 0 + (1) * (p.m1 * p.m1)
          ring)
      (by show (1) * ((1) * (p.m1 * p.m1 * p.m1) + 0 * (p.m1 * p.m1) + 0 * (2 * p.m1) + 0 * (2)) = (2) * 0 + (1) * (p.m1 * p.m1 * p.m1)
          ring)
      (by show (1) * ((1) * (-(p.m1 * p.m1)) + 0 * (2)) = (2) * 0 + (1) * (-(p.m1 * p.m1))
          ring)
      (by show (1) * ((1) * (-(p.m1 * p.m1 * p.m1)) + 0 * (-(p.m1 * p.m1)) + 0 * (2 * p.m1) + 0 * (2)) = (2) * 0 + (1) * (-(p.m1 * p.m1 * p.m1))
          ring)
      (by show (1) * ((1) * (-(p.m1 * p.m1 * p.m1 * p.m1)) + 0 * (-(p.m1 * p.m1 * p.m1)) + 0 * (-(p.m1 * p.m1)) + 0 * (p.m1 * p.m1) + 0 * (2 * p.m1) + 0 * (2)) = (2) * 0 + (1) * (-(p.m1 * p.m1 * p.m1 * p.m1))
          ring))

theorem pr_0_6 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨0, by decide⟩) (VV p ⟨6, by decide⟩) l = ab.1 * ZA p ⟨0, by decide⟩ l + ab.2 * ZB p ⟨6, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (1)) m43 one_ne'
    (fin7_all
      (by show (1) * ((1) * (2)) = (2) * (1) + (1) * 0
          ring)
      (by show (1) * ((1) * (2 * p.m2) + 0 * (2)) = (2) * 0 + (1) * (2 * p.m2)
          ring)
      (by show (1) * ((1) * (p.m2 * p.m2) + 0 * (2 * p.m2) + 0 * (2)) = (2) * 0 + (1) * (p.m2 * p.m2)
          ring)
      (by show (1) * ((1) * (p.m2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2) + 0 * (2 * p.m2) + 0 * (2)) = (2) * 0 + (1) * (p.m2 * p.m2 * p.m2)
          ring)
      (by show (1) * ((1) * (-(p.m2 * p.m2)) + 0 * (2)) = (2) * 0 + (1) * (-(p.m2 * p.m2))
          ring)
      (by show (1) * ((1) * (-(p.m2 * p.m2 * p.m2)) + 0 * (-(p.m2 * p.m2)) + 0 * (2 * p.m2) + 0 * (2)) = (2) * 0 + (1) * (-(p.m2 * p.m2 * p.m2))
          ring)
      (by show (1) * ((1) * (-(p.m2 * p.m2 * p.m2 * p.m2)) + 0 * (-(p.m2 * p.m2 * p.m2)) + 0 * (-(p.m2 * p.m2)) + 0 * (p.m2 * p.m2) + 0 * (2 * p.m2) + 0 * (2)) = (2) * 0 + (1) * (-(p.m2 * p.m2 * p.m2 * p.m2))
          ring))

theorem pr_1_0 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨1, by decide⟩) (VV p ⟨0, by decide⟩) l = ab.1 * ZA p ⟨1, by decide⟩ l + ab.2 * ZB p ⟨0, by decide⟩ l :=
  incl_of_scaled (a := (p.a0)) (b := (2)) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * (1)) = (p.a0) * 0 + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * (1)) = (p.a0) * 0 + (2) * (1)
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.a0) * (1)) = (p.a0) * (1) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.a0) * 0 + (p.a0 * p.a0) * (1)) = (p.a0) * (p.a0) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (p.a0) * (1)) = (p.a0) * (1) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.a0) * 0 + (p.a0 * p.a0) * (1)) = (p.a0) * (p.a0) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.a0) * 0 + (p.a0) * 0 + (p.a0 * p.a0) * 0 + (p.a0 * p.a0 * p.a0) * (1)) = (p.a0) * (p.a0 * p.a0) + (2) * 0
          ring))

theorem pr_1_1 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨1, by decide⟩) (VV p ⟨1, by decide⟩) l = ab.1 * ZA p ⟨1, by decide⟩ l + ab.2 * ZB p ⟨1, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (-(2))) m43 g.d0
    (fin7_all
      (by show (p.a0 - p.b0) * (0 * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.a0 - p.b0) * (0 * 0 + (2) * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.a0 - p.b0) * (0 * (1) + (2) * 0 + (p.a0) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.a0 - p.b0) * (0 * (p.b0) + (2) * (1) + (p.a0) * 0 + (p.a0 * p.a0) * 0) = (2) * (p.a0) + (-(2)) * (p.b0)
          ring)
      (by show (p.a0 - p.b0) * (0 * (1) + (p.a0) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.a0 - p.b0) * (0 * (p.b0) + (2) * (1) + (p.a0) * 0 + (p.a0 * p.a0) * 0) = (2) * (p.a0) + (-(2)) * (p.b0)
          ring)
      (by show (p.a0 - p.b0) * (0 * (p.b0 * p.b0) + (2) * (p.b0) + (p.a0) * (1) + (p.a0) * (1) + (p.a0 * p.a0) * 0 + (p.a0 * p.a0 * p.a0) * 0) = (2) * (p.a0 * p.a0) + (-(2)) * (p.b0 * p.b0)
          ring))

theorem pr_1_2 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨1, by decide⟩) (VV p ⟨2, by decide⟩) l = ab.1 * ZA p ⟨1, by decide⟩ l + ab.2 * ZB p ⟨2, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (-(2))) m43 g.d1
    (fin7_all
      (by show (p.a0 - p.b1) * (0 * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.a0 - p.b1) * (0 * 0 + (2) * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.a0 - p.b1) * (0 * (1) + (2) * 0 + (p.a0) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.a0 - p.b1) * (0 * (p.b1) + (2) * (1) + (p.a0) * 0 + (p.a0 * p.a0) * 0) = (2) * (p.a0) + (-(2)) * (p.b1)
          ring)
      (by show (p.a0 - p.b1) * (0 * (1) + (p.a0) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.a0 - p.b1) * (0 * (p.b1) + (2) * (1) + (p.a0) * 0 + (p.a0 * p.a0) * 0) = (2) * (p.a0) + (-(2)) * (p.b1)
          ring)
      (by show (p.a0 - p.b1) * (0 * (p.b1 * p.b1) + (2) * (p.b1) + (p.a0) * (1) + (p.a0) * (1) + (p.a0 * p.a0) * 0 + (p.a0 * p.a0 * p.a0) * 0) = (2) * (p.a0 * p.a0) + (-(2)) * (p.b1 * p.b1)
          ring))

theorem pr_1_3 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨1, by decide⟩) (VV p ⟨3, by decide⟩) l = ab.1 * ZA p ⟨1, by decide⟩ l + ab.2 * ZB p ⟨3, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.a0) * 0) = 0 * (1) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.a0) * 0 + (p.a0 * p.a0) * 0) = 0 * (p.a0) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (p.a0) * 0) = 0 * (1) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.a0) * 0 + (p.a0 * p.a0) * 0) = 0 * (p.a0) + 0 * 0
          ring)
      (by show (1) * (0 * (1) + (2) * 0 + (p.a0) * 0 + (p.a0) * 0 + (p.a0 * p.a0) * 0 + (p.a0 * p.a0 * p.a0) * 0) = 0 * (p.a0 * p.a0) + 0 * (1)
          ring))

theorem pr_1_4 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨1, by decide⟩) (VV p ⟨4, by decide⟩) l = ab.1 * ZA p ⟨1, by decide⟩ l + ab.2 * ZB p ⟨4, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.a0 * p.m0 + 2 * p.m0 * p.m0)) (b := (2)) m43 g.d2
    (fin7_all
      (by show (p.m0) * (0 * (2)) = (2 * p.a0 * p.m0 + 2 * p.m0 * p.m0) * 0 + (2) * 0
          ring)
      (by show (p.m0) * (0 * (2 * p.m0) + (2) * (2)) = (2 * p.a0 * p.m0 + 2 * p.m0 * p.m0) * 0 + (2) * (2 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0) + (2) * (2 * p.m0) + (p.a0) * (2)) = (2 * p.a0 * p.m0 + 2 * p.m0 * p.m0) * (1) + (2) * (p.m0 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 * p.m0) + (2) * (p.m0 * p.m0) + (p.a0) * (2 * p.m0) + (p.a0 * p.a0) * (2)) = (2 * p.a0 * p.m0 + 2 * p.m0 * p.m0) * (p.a0) + (2) * (p.m0 * p.m0 * p.m0)
          ring)
      (by show (p.m0) * (0 * (-(p.m0 * p.m0)) + (p.a0) * (2)) = (2 * p.a0 * p.m0 + 2 * p.m0 * p.m0) * (1) + (2) * (-(p.m0 * p.m0))
          ring)
      (by show (p.m0) * (0 * (-(p.m0 * p.m0 * p.m0)) + (2) * (-(p.m0 * p.m0)) + (p.a0) * (2 * p.m0) + (p.a0 * p.a0) * (2)) = (2 * p.a0 * p.m0 + 2 * p.m0 * p.m0) * (p.a0) + (2) * (-(p.m0 * p.m0 * p.m0))
          ring)
      (by show (p.m0) * (0 * (-(p.m0 * p.m0 * p.m0 * p.m0)) + (2) * (-(p.m0 * p.m0 * p.m0)) + (p.a0) * (-(p.m0 * p.m0)) + (p.a0) * (p.m0 * p.m0) + (p.a0 * p.a0) * (2 * p.m0) + (p.a0 * p.a0 * p.a0) * (2)) = (2 * p.a0 * p.m0 + 2 * p.m0 * p.m0) * (p.a0 * p.a0) + (2) * (-(p.m0 * p.m0 * p.m0 * p.m0))
          ring))

theorem pr_1_5 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨1, by decide⟩) (VV p ⟨5, by decide⟩) l = ab.1 * ZA p ⟨1, by decide⟩ l + ab.2 * ZB p ⟨5, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.a0 * p.m1 + 2 * p.m1 * p.m1)) (b := (2)) m43 g.d3
    (fin7_all
      (by show (p.m1) * (0 * (2)) = (2 * p.a0 * p.m1 + 2 * p.m1 * p.m1) * 0 + (2) * 0
          ring)
      (by show (p.m1) * (0 * (2 * p.m1) + (2) * (2)) = (2 * p.a0 * p.m1 + 2 * p.m1 * p.m1) * 0 + (2) * (2 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1) + (2) * (2 * p.m1) + (p.a0) * (2)) = (2 * p.a0 * p.m1 + 2 * p.m1 * p.m1) * (1) + (2) * (p.m1 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 * p.m1) + (2) * (p.m1 * p.m1) + (p.a0) * (2 * p.m1) + (p.a0 * p.a0) * (2)) = (2 * p.a0 * p.m1 + 2 * p.m1 * p.m1) * (p.a0) + (2) * (p.m1 * p.m1 * p.m1)
          ring)
      (by show (p.m1) * (0 * (-(p.m1 * p.m1)) + (p.a0) * (2)) = (2 * p.a0 * p.m1 + 2 * p.m1 * p.m1) * (1) + (2) * (-(p.m1 * p.m1))
          ring)
      (by show (p.m1) * (0 * (-(p.m1 * p.m1 * p.m1)) + (2) * (-(p.m1 * p.m1)) + (p.a0) * (2 * p.m1) + (p.a0 * p.a0) * (2)) = (2 * p.a0 * p.m1 + 2 * p.m1 * p.m1) * (p.a0) + (2) * (-(p.m1 * p.m1 * p.m1))
          ring)
      (by show (p.m1) * (0 * (-(p.m1 * p.m1 * p.m1 * p.m1)) + (2) * (-(p.m1 * p.m1 * p.m1)) + (p.a0) * (-(p.m1 * p.m1)) + (p.a0) * (p.m1 * p.m1) + (p.a0 * p.a0) * (2 * p.m1) + (p.a0 * p.a0 * p.a0) * (2)) = (2 * p.a0 * p.m1 + 2 * p.m1 * p.m1) * (p.a0 * p.a0) + (2) * (-(p.m1 * p.m1 * p.m1 * p.m1))
          ring))

theorem pr_1_6 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨1, by decide⟩) (VV p ⟨6, by decide⟩) l = ab.1 * ZA p ⟨1, by decide⟩ l + ab.2 * ZB p ⟨6, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.a0 * p.m2 + 2 * p.m2 * p.m2)) (b := (2)) m43 g.d4
    (fin7_all
      (by show (p.m2) * (0 * (2)) = (2 * p.a0 * p.m2 + 2 * p.m2 * p.m2) * 0 + (2) * 0
          ring)
      (by show (p.m2) * (0 * (2 * p.m2) + (2) * (2)) = (2 * p.a0 * p.m2 + 2 * p.m2 * p.m2) * 0 + (2) * (2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2) + (2) * (2 * p.m2) + (p.a0) * (2)) = (2 * p.a0 * p.m2 + 2 * p.m2 * p.m2) * (1) + (2) * (p.m2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 * p.m2) + (2) * (p.m2 * p.m2) + (p.a0) * (2 * p.m2) + (p.a0 * p.a0) * (2)) = (2 * p.a0 * p.m2 + 2 * p.m2 * p.m2) * (p.a0) + (2) * (p.m2 * p.m2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (-(p.m2 * p.m2)) + (p.a0) * (2)) = (2 * p.a0 * p.m2 + 2 * p.m2 * p.m2) * (1) + (2) * (-(p.m2 * p.m2))
          ring)
      (by show (p.m2) * (0 * (-(p.m2 * p.m2 * p.m2)) + (2) * (-(p.m2 * p.m2)) + (p.a0) * (2 * p.m2) + (p.a0 * p.a0) * (2)) = (2 * p.a0 * p.m2 + 2 * p.m2 * p.m2) * (p.a0) + (2) * (-(p.m2 * p.m2 * p.m2))
          ring)
      (by show (p.m2) * (0 * (-(p.m2 * p.m2 * p.m2 * p.m2)) + (2) * (-(p.m2 * p.m2 * p.m2)) + (p.a0) * (-(p.m2 * p.m2)) + (p.a0) * (p.m2 * p.m2) + (p.a0 * p.a0) * (2 * p.m2) + (p.a0 * p.a0 * p.a0) * (2)) = (2 * p.a0 * p.m2 + 2 * p.m2 * p.m2) * (p.a0 * p.a0) + (2) * (-(p.m2 * p.m2 * p.m2 * p.m2))
          ring))

theorem pr_2_0 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨2, by decide⟩) (VV p ⟨0, by decide⟩) l = ab.1 * ZA p ⟨2, by decide⟩ l + ab.2 * ZB p ⟨0, by decide⟩ l :=
  incl_of_scaled (a := (p.a1)) (b := (2)) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * (1)) = (p.a1) * 0 + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * (1)) = (p.a1) * 0 + (2) * (1)
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.a1) * (1)) = (p.a1) * (1) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.a1) * 0 + (p.a1 * p.a1) * (1)) = (p.a1) * (p.a1) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (p.a1) * (1)) = (p.a1) * (1) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.a1) * 0 + (p.a1 * p.a1) * (1)) = (p.a1) * (p.a1) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.a1) * 0 + (p.a1) * 0 + (p.a1 * p.a1) * 0 + (p.a1 * p.a1 * p.a1) * (1)) = (p.a1) * (p.a1 * p.a1) + (2) * 0
          ring))

theorem pr_2_1 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨2, by decide⟩) (VV p ⟨1, by decide⟩) l = ab.1 * ZA p ⟨2, by decide⟩ l + ab.2 * ZB p ⟨1, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (-(2))) m43 g.d5
    (fin7_all
      (by show (p.a1 - p.b0) * (0 * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.a1 - p.b0) * (0 * 0 + (2) * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.a1 - p.b0) * (0 * (1) + (2) * 0 + (p.a1) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.a1 - p.b0) * (0 * (p.b0) + (2) * (1) + (p.a1) * 0 + (p.a1 * p.a1) * 0) = (2) * (p.a1) + (-(2)) * (p.b0)
          ring)
      (by show (p.a1 - p.b0) * (0 * (1) + (p.a1) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.a1 - p.b0) * (0 * (p.b0) + (2) * (1) + (p.a1) * 0 + (p.a1 * p.a1) * 0) = (2) * (p.a1) + (-(2)) * (p.b0)
          ring)
      (by show (p.a1 - p.b0) * (0 * (p.b0 * p.b0) + (2) * (p.b0) + (p.a1) * (1) + (p.a1) * (1) + (p.a1 * p.a1) * 0 + (p.a1 * p.a1 * p.a1) * 0) = (2) * (p.a1 * p.a1) + (-(2)) * (p.b0 * p.b0)
          ring))

theorem pr_2_2 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨2, by decide⟩) (VV p ⟨2, by decide⟩) l = ab.1 * ZA p ⟨2, by decide⟩ l + ab.2 * ZB p ⟨2, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (-(2))) m43 g.d6
    (fin7_all
      (by show (p.a1 - p.b1) * (0 * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.a1 - p.b1) * (0 * 0 + (2) * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.a1 - p.b1) * (0 * (1) + (2) * 0 + (p.a1) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.a1 - p.b1) * (0 * (p.b1) + (2) * (1) + (p.a1) * 0 + (p.a1 * p.a1) * 0) = (2) * (p.a1) + (-(2)) * (p.b1)
          ring)
      (by show (p.a1 - p.b1) * (0 * (1) + (p.a1) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.a1 - p.b1) * (0 * (p.b1) + (2) * (1) + (p.a1) * 0 + (p.a1 * p.a1) * 0) = (2) * (p.a1) + (-(2)) * (p.b1)
          ring)
      (by show (p.a1 - p.b1) * (0 * (p.b1 * p.b1) + (2) * (p.b1) + (p.a1) * (1) + (p.a1) * (1) + (p.a1 * p.a1) * 0 + (p.a1 * p.a1 * p.a1) * 0) = (2) * (p.a1 * p.a1) + (-(2)) * (p.b1 * p.b1)
          ring))

theorem pr_2_3 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨2, by decide⟩) (VV p ⟨3, by decide⟩) l = ab.1 * ZA p ⟨2, by decide⟩ l + ab.2 * ZB p ⟨3, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.a1) * 0) = 0 * (1) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.a1) * 0 + (p.a1 * p.a1) * 0) = 0 * (p.a1) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (p.a1) * 0) = 0 * (1) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.a1) * 0 + (p.a1 * p.a1) * 0) = 0 * (p.a1) + 0 * 0
          ring)
      (by show (1) * (0 * (1) + (2) * 0 + (p.a1) * 0 + (p.a1) * 0 + (p.a1 * p.a1) * 0 + (p.a1 * p.a1 * p.a1) * 0) = 0 * (p.a1 * p.a1) + 0 * (1)
          ring))

theorem pr_2_4 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨2, by decide⟩) (VV p ⟨4, by decide⟩) l = ab.1 * ZA p ⟨2, by decide⟩ l + ab.2 * ZB p ⟨4, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.a1 * p.m0 + 2 * p.m0 * p.m0)) (b := (2)) m43 g.d2
    (fin7_all
      (by show (p.m0) * (0 * (2)) = (2 * p.a1 * p.m0 + 2 * p.m0 * p.m0) * 0 + (2) * 0
          ring)
      (by show (p.m0) * (0 * (2 * p.m0) + (2) * (2)) = (2 * p.a1 * p.m0 + 2 * p.m0 * p.m0) * 0 + (2) * (2 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0) + (2) * (2 * p.m0) + (p.a1) * (2)) = (2 * p.a1 * p.m0 + 2 * p.m0 * p.m0) * (1) + (2) * (p.m0 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 * p.m0) + (2) * (p.m0 * p.m0) + (p.a1) * (2 * p.m0) + (p.a1 * p.a1) * (2)) = (2 * p.a1 * p.m0 + 2 * p.m0 * p.m0) * (p.a1) + (2) * (p.m0 * p.m0 * p.m0)
          ring)
      (by show (p.m0) * (0 * (-(p.m0 * p.m0)) + (p.a1) * (2)) = (2 * p.a1 * p.m0 + 2 * p.m0 * p.m0) * (1) + (2) * (-(p.m0 * p.m0))
          ring)
      (by show (p.m0) * (0 * (-(p.m0 * p.m0 * p.m0)) + (2) * (-(p.m0 * p.m0)) + (p.a1) * (2 * p.m0) + (p.a1 * p.a1) * (2)) = (2 * p.a1 * p.m0 + 2 * p.m0 * p.m0) * (p.a1) + (2) * (-(p.m0 * p.m0 * p.m0))
          ring)
      (by show (p.m0) * (0 * (-(p.m0 * p.m0 * p.m0 * p.m0)) + (2) * (-(p.m0 * p.m0 * p.m0)) + (p.a1) * (-(p.m0 * p.m0)) + (p.a1) * (p.m0 * p.m0) + (p.a1 * p.a1) * (2 * p.m0) + (p.a1 * p.a1 * p.a1) * (2)) = (2 * p.a1 * p.m0 + 2 * p.m0 * p.m0) * (p.a1 * p.a1) + (2) * (-(p.m0 * p.m0 * p.m0 * p.m0))
          ring))

theorem pr_2_5 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨2, by decide⟩) (VV p ⟨5, by decide⟩) l = ab.1 * ZA p ⟨2, by decide⟩ l + ab.2 * ZB p ⟨5, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.a1 * p.m1 + 2 * p.m1 * p.m1)) (b := (2)) m43 g.d3
    (fin7_all
      (by show (p.m1) * (0 * (2)) = (2 * p.a1 * p.m1 + 2 * p.m1 * p.m1) * 0 + (2) * 0
          ring)
      (by show (p.m1) * (0 * (2 * p.m1) + (2) * (2)) = (2 * p.a1 * p.m1 + 2 * p.m1 * p.m1) * 0 + (2) * (2 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1) + (2) * (2 * p.m1) + (p.a1) * (2)) = (2 * p.a1 * p.m1 + 2 * p.m1 * p.m1) * (1) + (2) * (p.m1 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 * p.m1) + (2) * (p.m1 * p.m1) + (p.a1) * (2 * p.m1) + (p.a1 * p.a1) * (2)) = (2 * p.a1 * p.m1 + 2 * p.m1 * p.m1) * (p.a1) + (2) * (p.m1 * p.m1 * p.m1)
          ring)
      (by show (p.m1) * (0 * (-(p.m1 * p.m1)) + (p.a1) * (2)) = (2 * p.a1 * p.m1 + 2 * p.m1 * p.m1) * (1) + (2) * (-(p.m1 * p.m1))
          ring)
      (by show (p.m1) * (0 * (-(p.m1 * p.m1 * p.m1)) + (2) * (-(p.m1 * p.m1)) + (p.a1) * (2 * p.m1) + (p.a1 * p.a1) * (2)) = (2 * p.a1 * p.m1 + 2 * p.m1 * p.m1) * (p.a1) + (2) * (-(p.m1 * p.m1 * p.m1))
          ring)
      (by show (p.m1) * (0 * (-(p.m1 * p.m1 * p.m1 * p.m1)) + (2) * (-(p.m1 * p.m1 * p.m1)) + (p.a1) * (-(p.m1 * p.m1)) + (p.a1) * (p.m1 * p.m1) + (p.a1 * p.a1) * (2 * p.m1) + (p.a1 * p.a1 * p.a1) * (2)) = (2 * p.a1 * p.m1 + 2 * p.m1 * p.m1) * (p.a1 * p.a1) + (2) * (-(p.m1 * p.m1 * p.m1 * p.m1))
          ring))

theorem pr_2_6 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨2, by decide⟩) (VV p ⟨6, by decide⟩) l = ab.1 * ZA p ⟨2, by decide⟩ l + ab.2 * ZB p ⟨6, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.a1 * p.m2 + 2 * p.m2 * p.m2)) (b := (2)) m43 g.d4
    (fin7_all
      (by show (p.m2) * (0 * (2)) = (2 * p.a1 * p.m2 + 2 * p.m2 * p.m2) * 0 + (2) * 0
          ring)
      (by show (p.m2) * (0 * (2 * p.m2) + (2) * (2)) = (2 * p.a1 * p.m2 + 2 * p.m2 * p.m2) * 0 + (2) * (2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2) + (2) * (2 * p.m2) + (p.a1) * (2)) = (2 * p.a1 * p.m2 + 2 * p.m2 * p.m2) * (1) + (2) * (p.m2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 * p.m2) + (2) * (p.m2 * p.m2) + (p.a1) * (2 * p.m2) + (p.a1 * p.a1) * (2)) = (2 * p.a1 * p.m2 + 2 * p.m2 * p.m2) * (p.a1) + (2) * (p.m2 * p.m2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (-(p.m2 * p.m2)) + (p.a1) * (2)) = (2 * p.a1 * p.m2 + 2 * p.m2 * p.m2) * (1) + (2) * (-(p.m2 * p.m2))
          ring)
      (by show (p.m2) * (0 * (-(p.m2 * p.m2 * p.m2)) + (2) * (-(p.m2 * p.m2)) + (p.a1) * (2 * p.m2) + (p.a1 * p.a1) * (2)) = (2 * p.a1 * p.m2 + 2 * p.m2 * p.m2) * (p.a1) + (2) * (-(p.m2 * p.m2 * p.m2))
          ring)
      (by show (p.m2) * (0 * (-(p.m2 * p.m2 * p.m2 * p.m2)) + (2) * (-(p.m2 * p.m2 * p.m2)) + (p.a1) * (-(p.m2 * p.m2)) + (p.a1) * (p.m2 * p.m2) + (p.a1 * p.a1) * (2 * p.m2) + (p.a1 * p.a1 * p.a1) * (2)) = (2 * p.a1 * p.m2 + 2 * p.m2 * p.m2) * (p.a1 * p.a1) + (2) * (-(p.m2 * p.m2 * p.m2 * p.m2))
          ring))

theorem pr_3_0 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨3, by decide⟩) (VV p ⟨0, by decide⟩) l = ab.1 * ZA p ⟨3, by decide⟩ l + ab.2 * ZB p ⟨0, by decide⟩ l :=
  incl_of_scaled (a := (p.a2)) (b := (2)) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * (1)) = (p.a2) * 0 + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * (1)) = (p.a2) * 0 + (2) * (1)
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.a2) * (1)) = (p.a2) * (1) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.a2) * 0 + (p.a2 * p.a2) * (1)) = (p.a2) * (p.a2) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (p.a2) * (1)) = (p.a2) * (1) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.a2) * 0 + (p.a2 * p.a2) * (1)) = (p.a2) * (p.a2) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.a2) * 0 + (p.a2) * 0 + (p.a2 * p.a2) * 0 + (p.a2 * p.a2 * p.a2) * (1)) = (p.a2) * (p.a2 * p.a2) + (2) * 0
          ring))

theorem pr_3_1 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨3, by decide⟩) (VV p ⟨1, by decide⟩) l = ab.1 * ZA p ⟨3, by decide⟩ l + ab.2 * ZB p ⟨1, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (-(2))) m43 g.d7
    (fin7_all
      (by show (p.a2 - p.b0) * (0 * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.a2 - p.b0) * (0 * 0 + (2) * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.a2 - p.b0) * (0 * (1) + (2) * 0 + (p.a2) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.a2 - p.b0) * (0 * (p.b0) + (2) * (1) + (p.a2) * 0 + (p.a2 * p.a2) * 0) = (2) * (p.a2) + (-(2)) * (p.b0)
          ring)
      (by show (p.a2 - p.b0) * (0 * (1) + (p.a2) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.a2 - p.b0) * (0 * (p.b0) + (2) * (1) + (p.a2) * 0 + (p.a2 * p.a2) * 0) = (2) * (p.a2) + (-(2)) * (p.b0)
          ring)
      (by show (p.a2 - p.b0) * (0 * (p.b0 * p.b0) + (2) * (p.b0) + (p.a2) * (1) + (p.a2) * (1) + (p.a2 * p.a2) * 0 + (p.a2 * p.a2 * p.a2) * 0) = (2) * (p.a2 * p.a2) + (-(2)) * (p.b0 * p.b0)
          ring))

theorem pr_3_2 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨3, by decide⟩) (VV p ⟨2, by decide⟩) l = ab.1 * ZA p ⟨3, by decide⟩ l + ab.2 * ZB p ⟨2, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (-(2))) m43 g.d8
    (fin7_all
      (by show (p.a2 - p.b1) * (0 * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.a2 - p.b1) * (0 * 0 + (2) * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.a2 - p.b1) * (0 * (1) + (2) * 0 + (p.a2) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.a2 - p.b1) * (0 * (p.b1) + (2) * (1) + (p.a2) * 0 + (p.a2 * p.a2) * 0) = (2) * (p.a2) + (-(2)) * (p.b1)
          ring)
      (by show (p.a2 - p.b1) * (0 * (1) + (p.a2) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.a2 - p.b1) * (0 * (p.b1) + (2) * (1) + (p.a2) * 0 + (p.a2 * p.a2) * 0) = (2) * (p.a2) + (-(2)) * (p.b1)
          ring)
      (by show (p.a2 - p.b1) * (0 * (p.b1 * p.b1) + (2) * (p.b1) + (p.a2) * (1) + (p.a2) * (1) + (p.a2 * p.a2) * 0 + (p.a2 * p.a2 * p.a2) * 0) = (2) * (p.a2 * p.a2) + (-(2)) * (p.b1 * p.b1)
          ring))

theorem pr_3_3 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨3, by decide⟩) (VV p ⟨3, by decide⟩) l = ab.1 * ZA p ⟨3, by decide⟩ l + ab.2 * ZB p ⟨3, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.a2) * 0) = 0 * (1) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.a2) * 0 + (p.a2 * p.a2) * 0) = 0 * (p.a2) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (p.a2) * 0) = 0 * (1) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.a2) * 0 + (p.a2 * p.a2) * 0) = 0 * (p.a2) + 0 * 0
          ring)
      (by show (1) * (0 * (1) + (2) * 0 + (p.a2) * 0 + (p.a2) * 0 + (p.a2 * p.a2) * 0 + (p.a2 * p.a2 * p.a2) * 0) = 0 * (p.a2 * p.a2) + 0 * (1)
          ring))

theorem pr_3_4 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨3, by decide⟩) (VV p ⟨4, by decide⟩) l = ab.1 * ZA p ⟨3, by decide⟩ l + ab.2 * ZB p ⟨4, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.a2 * p.m0 + 2 * p.m0 * p.m0)) (b := (2)) m43 g.d2
    (fin7_all
      (by show (p.m0) * (0 * (2)) = (2 * p.a2 * p.m0 + 2 * p.m0 * p.m0) * 0 + (2) * 0
          ring)
      (by show (p.m0) * (0 * (2 * p.m0) + (2) * (2)) = (2 * p.a2 * p.m0 + 2 * p.m0 * p.m0) * 0 + (2) * (2 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0) + (2) * (2 * p.m0) + (p.a2) * (2)) = (2 * p.a2 * p.m0 + 2 * p.m0 * p.m0) * (1) + (2) * (p.m0 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 * p.m0) + (2) * (p.m0 * p.m0) + (p.a2) * (2 * p.m0) + (p.a2 * p.a2) * (2)) = (2 * p.a2 * p.m0 + 2 * p.m0 * p.m0) * (p.a2) + (2) * (p.m0 * p.m0 * p.m0)
          ring)
      (by show (p.m0) * (0 * (-(p.m0 * p.m0)) + (p.a2) * (2)) = (2 * p.a2 * p.m0 + 2 * p.m0 * p.m0) * (1) + (2) * (-(p.m0 * p.m0))
          ring)
      (by show (p.m0) * (0 * (-(p.m0 * p.m0 * p.m0)) + (2) * (-(p.m0 * p.m0)) + (p.a2) * (2 * p.m0) + (p.a2 * p.a2) * (2)) = (2 * p.a2 * p.m0 + 2 * p.m0 * p.m0) * (p.a2) + (2) * (-(p.m0 * p.m0 * p.m0))
          ring)
      (by show (p.m0) * (0 * (-(p.m0 * p.m0 * p.m0 * p.m0)) + (2) * (-(p.m0 * p.m0 * p.m0)) + (p.a2) * (-(p.m0 * p.m0)) + (p.a2) * (p.m0 * p.m0) + (p.a2 * p.a2) * (2 * p.m0) + (p.a2 * p.a2 * p.a2) * (2)) = (2 * p.a2 * p.m0 + 2 * p.m0 * p.m0) * (p.a2 * p.a2) + (2) * (-(p.m0 * p.m0 * p.m0 * p.m0))
          ring))

theorem pr_3_5 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨3, by decide⟩) (VV p ⟨5, by decide⟩) l = ab.1 * ZA p ⟨3, by decide⟩ l + ab.2 * ZB p ⟨5, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.a2 * p.m1 + 2 * p.m1 * p.m1)) (b := (2)) m43 g.d3
    (fin7_all
      (by show (p.m1) * (0 * (2)) = (2 * p.a2 * p.m1 + 2 * p.m1 * p.m1) * 0 + (2) * 0
          ring)
      (by show (p.m1) * (0 * (2 * p.m1) + (2) * (2)) = (2 * p.a2 * p.m1 + 2 * p.m1 * p.m1) * 0 + (2) * (2 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1) + (2) * (2 * p.m1) + (p.a2) * (2)) = (2 * p.a2 * p.m1 + 2 * p.m1 * p.m1) * (1) + (2) * (p.m1 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 * p.m1) + (2) * (p.m1 * p.m1) + (p.a2) * (2 * p.m1) + (p.a2 * p.a2) * (2)) = (2 * p.a2 * p.m1 + 2 * p.m1 * p.m1) * (p.a2) + (2) * (p.m1 * p.m1 * p.m1)
          ring)
      (by show (p.m1) * (0 * (-(p.m1 * p.m1)) + (p.a2) * (2)) = (2 * p.a2 * p.m1 + 2 * p.m1 * p.m1) * (1) + (2) * (-(p.m1 * p.m1))
          ring)
      (by show (p.m1) * (0 * (-(p.m1 * p.m1 * p.m1)) + (2) * (-(p.m1 * p.m1)) + (p.a2) * (2 * p.m1) + (p.a2 * p.a2) * (2)) = (2 * p.a2 * p.m1 + 2 * p.m1 * p.m1) * (p.a2) + (2) * (-(p.m1 * p.m1 * p.m1))
          ring)
      (by show (p.m1) * (0 * (-(p.m1 * p.m1 * p.m1 * p.m1)) + (2) * (-(p.m1 * p.m1 * p.m1)) + (p.a2) * (-(p.m1 * p.m1)) + (p.a2) * (p.m1 * p.m1) + (p.a2 * p.a2) * (2 * p.m1) + (p.a2 * p.a2 * p.a2) * (2)) = (2 * p.a2 * p.m1 + 2 * p.m1 * p.m1) * (p.a2 * p.a2) + (2) * (-(p.m1 * p.m1 * p.m1 * p.m1))
          ring))

theorem pr_3_6 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨3, by decide⟩) (VV p ⟨6, by decide⟩) l = ab.1 * ZA p ⟨3, by decide⟩ l + ab.2 * ZB p ⟨6, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.a2 * p.m2 + 2 * p.m2 * p.m2)) (b := (2)) m43 g.d4
    (fin7_all
      (by show (p.m2) * (0 * (2)) = (2 * p.a2 * p.m2 + 2 * p.m2 * p.m2) * 0 + (2) * 0
          ring)
      (by show (p.m2) * (0 * (2 * p.m2) + (2) * (2)) = (2 * p.a2 * p.m2 + 2 * p.m2 * p.m2) * 0 + (2) * (2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2) + (2) * (2 * p.m2) + (p.a2) * (2)) = (2 * p.a2 * p.m2 + 2 * p.m2 * p.m2) * (1) + (2) * (p.m2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 * p.m2) + (2) * (p.m2 * p.m2) + (p.a2) * (2 * p.m2) + (p.a2 * p.a2) * (2)) = (2 * p.a2 * p.m2 + 2 * p.m2 * p.m2) * (p.a2) + (2) * (p.m2 * p.m2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (-(p.m2 * p.m2)) + (p.a2) * (2)) = (2 * p.a2 * p.m2 + 2 * p.m2 * p.m2) * (1) + (2) * (-(p.m2 * p.m2))
          ring)
      (by show (p.m2) * (0 * (-(p.m2 * p.m2 * p.m2)) + (2) * (-(p.m2 * p.m2)) + (p.a2) * (2 * p.m2) + (p.a2 * p.a2) * (2)) = (2 * p.a2 * p.m2 + 2 * p.m2 * p.m2) * (p.a2) + (2) * (-(p.m2 * p.m2 * p.m2))
          ring)
      (by show (p.m2) * (0 * (-(p.m2 * p.m2 * p.m2 * p.m2)) + (2) * (-(p.m2 * p.m2 * p.m2)) + (p.a2) * (-(p.m2 * p.m2)) + (p.a2) * (p.m2 * p.m2) + (p.a2 * p.a2) * (2 * p.m2) + (p.a2 * p.a2 * p.a2) * (2)) = (2 * p.a2 * p.m2 + 2 * p.m2 * p.m2) * (p.a2 * p.a2) + (2) * (-(p.m2 * p.m2 * p.m2 * p.m2))
          ring))

theorem pr_4_0 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨4, by decide⟩) (VV p ⟨0, by decide⟩) l = ab.1 * ZA p ⟨4, by decide⟩ l + ab.2 * ZB p ⟨0, by decide⟩ l :=
  incl_of_scaled (a := (1)) (b := 0) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * (1)) = (1) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * (1)) = (1) * 0 + 0 * (1)
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + 0 * (1)) = (1) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + 0 * 0 + 0 * (1)) = (1) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * (1)) = (1) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + 0 * 0 + 0 * (1)) = (1) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + (1) * (1)) = (1) * (1) + 0 * 0
          ring))

theorem pr_4_1 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨4, by decide⟩) (VV p ⟨1, by decide⟩) l = ab.1 * ZA p ⟨4, by decide⟩ l + ab.2 * ZB p ⟨1, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (1)
          ring)
      (by show (1) * (0 * (p.b0) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (p.b0)
          ring)
      (by show (1) * (0 * (1) + 0 * 0) = 0 * 0 + 0 * (1)
          ring)
      (by show (1) * (0 * (p.b0) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (p.b0)
          ring)
      (by show (1) * (0 * (p.b0 * p.b0) + 0 * (p.b0) + 0 * (1) + 0 * (1) + 0 * 0 + (1) * 0) = 0 * (1) + 0 * (p.b0 * p.b0)
          ring))

theorem pr_4_2 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨4, by decide⟩) (VV p ⟨2, by decide⟩) l = ab.1 * ZA p ⟨4, by decide⟩ l + ab.2 * ZB p ⟨2, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (1)
          ring)
      (by show (1) * (0 * (p.b1) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (p.b1)
          ring)
      (by show (1) * (0 * (1) + 0 * 0) = 0 * 0 + 0 * (1)
          ring)
      (by show (1) * (0 * (p.b1) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (p.b1)
          ring)
      (by show (1) * (0 * (p.b1 * p.b1) + 0 * (p.b1) + 0 * (1) + 0 * (1) + 0 * 0 + (1) * 0) = 0 * (1) + 0 * (p.b1 * p.b1)
          ring))

theorem pr_4_3 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨4, by decide⟩) (VV p ⟨3, by decide⟩) l = ab.1 * ZA p ⟨4, by decide⟩ l + ab.2 * ZB p ⟨3, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + 0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + 0 * 0 + 0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + 0 * 0 + 0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + (1) * 0) = 0 * (1) + 0 * (1)
          ring))

theorem pr_4_4 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨4, by decide⟩) (VV p ⟨4, by decide⟩) l = ab.1 * ZA p ⟨4, by decide⟩ l + ab.2 * ZB p ⟨4, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := 0) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * (2)) = (2) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * (2 * p.m0) + 0 * (2)) = (2) * 0 + 0 * (2 * p.m0)
          ring)
      (by show (1) * (0 * (p.m0 * p.m0) + 0 * (2 * p.m0) + 0 * (2)) = (2) * 0 + 0 * (p.m0 * p.m0)
          ring)
      (by show (1) * (0 * (p.m0 * p.m0 * p.m0) + 0 * (p.m0 * p.m0) + 0 * (2 * p.m0) + 0 * (2)) = (2) * 0 + 0 * (p.m0 * p.m0 * p.m0)
          ring)
      (by show (1) * (0 * (-(p.m0 * p.m0)) + 0 * (2)) = (2) * 0 + 0 * (-(p.m0 * p.m0))
          ring)
      (by show (1) * (0 * (-(p.m0 * p.m0 * p.m0)) + 0 * (-(p.m0 * p.m0)) + 0 * (2 * p.m0) + 0 * (2)) = (2) * 0 + 0 * (-(p.m0 * p.m0 * p.m0))
          ring)
      (by show (1) * (0 * (-(p.m0 * p.m0 * p.m0 * p.m0)) + 0 * (-(p.m0 * p.m0 * p.m0)) + 0 * (-(p.m0 * p.m0)) + 0 * (p.m0 * p.m0) + 0 * (2 * p.m0) + (1) * (2)) = (2) * (1) + 0 * (-(p.m0 * p.m0 * p.m0 * p.m0))
          ring))

theorem pr_4_5 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨4, by decide⟩) (VV p ⟨5, by decide⟩) l = ab.1 * ZA p ⟨4, by decide⟩ l + ab.2 * ZB p ⟨5, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := 0) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * (2)) = (2) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * (2 * p.m1) + 0 * (2)) = (2) * 0 + 0 * (2 * p.m1)
          ring)
      (by show (1) * (0 * (p.m1 * p.m1) + 0 * (2 * p.m1) + 0 * (2)) = (2) * 0 + 0 * (p.m1 * p.m1)
          ring)
      (by show (1) * (0 * (p.m1 * p.m1 * p.m1) + 0 * (p.m1 * p.m1) + 0 * (2 * p.m1) + 0 * (2)) = (2) * 0 + 0 * (p.m1 * p.m1 * p.m1)
          ring)
      (by show (1) * (0 * (-(p.m1 * p.m1)) + 0 * (2)) = (2) * 0 + 0 * (-(p.m1 * p.m1))
          ring)
      (by show (1) * (0 * (-(p.m1 * p.m1 * p.m1)) + 0 * (-(p.m1 * p.m1)) + 0 * (2 * p.m1) + 0 * (2)) = (2) * 0 + 0 * (-(p.m1 * p.m1 * p.m1))
          ring)
      (by show (1) * (0 * (-(p.m1 * p.m1 * p.m1 * p.m1)) + 0 * (-(p.m1 * p.m1 * p.m1)) + 0 * (-(p.m1 * p.m1)) + 0 * (p.m1 * p.m1) + 0 * (2 * p.m1) + (1) * (2)) = (2) * (1) + 0 * (-(p.m1 * p.m1 * p.m1 * p.m1))
          ring))

theorem pr_4_6 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨4, by decide⟩) (VV p ⟨6, by decide⟩) l = ab.1 * ZA p ⟨4, by decide⟩ l + ab.2 * ZB p ⟨6, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := 0) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * (2)) = (2) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * (2 * p.m2) + 0 * (2)) = (2) * 0 + 0 * (2 * p.m2)
          ring)
      (by show (1) * (0 * (p.m2 * p.m2) + 0 * (2 * p.m2) + 0 * (2)) = (2) * 0 + 0 * (p.m2 * p.m2)
          ring)
      (by show (1) * (0 * (p.m2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2) + 0 * (2 * p.m2) + 0 * (2)) = (2) * 0 + 0 * (p.m2 * p.m2 * p.m2)
          ring)
      (by show (1) * (0 * (-(p.m2 * p.m2)) + 0 * (2)) = (2) * 0 + 0 * (-(p.m2 * p.m2))
          ring)
      (by show (1) * (0 * (-(p.m2 * p.m2 * p.m2)) + 0 * (-(p.m2 * p.m2)) + 0 * (2 * p.m2) + 0 * (2)) = (2) * 0 + 0 * (-(p.m2 * p.m2 * p.m2))
          ring)
      (by show (1) * (0 * (-(p.m2 * p.m2 * p.m2 * p.m2)) + 0 * (-(p.m2 * p.m2 * p.m2)) + 0 * (-(p.m2 * p.m2)) + 0 * (p.m2 * p.m2) + 0 * (2 * p.m2) + (1) * (2)) = (2) * (1) + 0 * (-(p.m2 * p.m2 * p.m2 * p.m2))
          ring))

theorem pr_5_0 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨5, by decide⟩) (VV p ⟨0, by decide⟩) l = ab.1 * ZA p ⟨5, by decide⟩ l + ab.2 * ZB p ⟨0, by decide⟩ l :=
  incl_of_scaled (a := (1)) (b := (-(2))) m43 g.d9
    (fin7_all
      (by show (p.nu) * (0 * (1)) = (1) * 0 + (-(2)) * 0
          ring)
      (by show (p.nu) * (0 * 0 + 0 * (1)) = (1) * (2) + (-(2)) * (1)
          ring)
      (by show (p.nu) * (0 * 0 + 0 * 0 + (1) * (1)) = (1) * (p.nu) + (-(2)) * 0
          ring)
      (by show (p.nu) * (0 * 0 + 0 * 0 + (1) * 0 + (p.nu) * (1)) = (1) * (p.nu * p.nu) + (-(2)) * 0
          ring)
      (by show (p.nu) * (0 * 0 + (-(1)) * (1)) = (1) * (-(p.nu)) + (-(2)) * 0
          ring)
      (by show (p.nu) * (0 * 0 + 0 * 0 + (-(1)) * 0 + (-(p.nu)) * (1)) = (1) * (-(p.nu * p.nu)) + (-(2)) * 0
          ring)
      (by show (p.nu) * (0 * 0 + 0 * 0 + (1) * 0 + (-(1)) * 0 + (-(p.nu)) * 0 + (-(p.nu * p.nu)) * (1)) = (1) * (-(p.nu * p.nu * p.nu)) + (-(2)) * 0
          ring))

theorem pr_5_1 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨5, by decide⟩) (VV p ⟨1, by decide⟩) l = ab.1 * ZA p ⟨5, by decide⟩ l + ab.2 * ZB p ⟨1, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0) = 0 * (2) + 0 * 0
          ring)
      (by show (1) * (0 * (1) + 0 * 0 + (1) * 0) = 0 * (p.nu) + 0 * (1)
          ring)
      (by show (1) * (0 * (p.b0) + 0 * (1) + (1) * 0 + (p.nu) * 0) = 0 * (p.nu * p.nu) + 0 * (p.b0)
          ring)
      (by show (1) * (0 * (1) + (-(1)) * 0) = 0 * (-(p.nu)) + 0 * (1)
          ring)
      (by show (1) * (0 * (p.b0) + 0 * (1) + (-(1)) * 0 + (-(p.nu)) * 0) = 0 * (-(p.nu * p.nu)) + 0 * (p.b0)
          ring)
      (by show (1) * (0 * (p.b0 * p.b0) + 0 * (p.b0) + (1) * (1) + (-(1)) * (1) + (-(p.nu)) * 0 + (-(p.nu * p.nu)) * 0) = 0 * (-(p.nu * p.nu * p.nu)) + 0 * (p.b0 * p.b0)
          ring))

theorem pr_5_2 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨5, by decide⟩) (VV p ⟨2, by decide⟩) l = ab.1 * ZA p ⟨5, by decide⟩ l + ab.2 * ZB p ⟨2, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0) = 0 * (2) + 0 * 0
          ring)
      (by show (1) * (0 * (1) + 0 * 0 + (1) * 0) = 0 * (p.nu) + 0 * (1)
          ring)
      (by show (1) * (0 * (p.b1) + 0 * (1) + (1) * 0 + (p.nu) * 0) = 0 * (p.nu * p.nu) + 0 * (p.b1)
          ring)
      (by show (1) * (0 * (1) + (-(1)) * 0) = 0 * (-(p.nu)) + 0 * (1)
          ring)
      (by show (1) * (0 * (p.b1) + 0 * (1) + (-(1)) * 0 + (-(p.nu)) * 0) = 0 * (-(p.nu * p.nu)) + 0 * (p.b1)
          ring)
      (by show (1) * (0 * (p.b1 * p.b1) + 0 * (p.b1) + (1) * (1) + (-(1)) * (1) + (-(p.nu)) * 0 + (-(p.nu * p.nu)) * 0) = 0 * (-(p.nu * p.nu * p.nu)) + 0 * (p.b1 * p.b1)
          ring))

theorem pr_5_3 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨5, by decide⟩) (VV p ⟨3, by decide⟩) l = ab.1 * ZA p ⟨5, by decide⟩ l + ab.2 * ZB p ⟨3, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0) = 0 * (2) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + (1) * 0) = 0 * (p.nu) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + (1) * 0 + (p.nu) * 0) = 0 * (p.nu * p.nu) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (-(1)) * 0) = 0 * (-(p.nu)) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + (-(1)) * 0 + (-(p.nu)) * 0) = 0 * (-(p.nu * p.nu)) + 0 * 0
          ring)
      (by show (1) * (0 * (1) + 0 * 0 + (1) * 0 + (-(1)) * 0 + (-(p.nu)) * 0 + (-(p.nu * p.nu)) * 0) = 0 * (-(p.nu * p.nu * p.nu)) + 0 * (1)
          ring))

theorem pr_5_4 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨5, by decide⟩) (VV p ⟨4, by decide⟩) l = ab.1 * ZA p ⟨5, by decide⟩ l + ab.2 * ZB p ⟨4, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.m0)) (b := (-(2))) m43 g.d10
    (fin7_all
      (by show (-(p.m0 * p.m0) + p.m0 * p.nu) * (0 * (2)) = (2 * p.m0) * 0 + (-(2)) * 0
          ring)
      (by show (-(p.m0 * p.m0) + p.m0 * p.nu) * (0 * (2 * p.m0) + 0 * (2)) = (2 * p.m0) * (2) + (-(2)) * (2 * p.m0)
          ring)
      (by show (-(p.m0 * p.m0) + p.m0 * p.nu) * (0 * (p.m0 * p.m0) + 0 * (2 * p.m0) + (1) * (2)) = (2 * p.m0) * (p.nu) + (-(2)) * (p.m0 * p.m0)
          ring)
      (by show (-(p.m0 * p.m0) + p.m0 * p.nu) * (0 * (p.m0 * p.m0 * p.m0) + 0 * (p.m0 * p.m0) + (1) * (2 * p.m0) + (p.nu) * (2)) = (2 * p.m0) * (p.nu * p.nu) + (-(2)) * (p.m0 * p.m0 * p.m0)
          ring)
      (by show (-(p.m0 * p.m0) + p.m0 * p.nu) * (0 * (-(p.m0 * p.m0)) + (-(1)) * (2)) = (2 * p.m0) * (-(p.nu)) + (-(2)) * (-(p.m0 * p.m0))
          ring)
      (by show (-(p.m0 * p.m0) + p.m0 * p.nu) * (0 * (-(p.m0 * p.m0 * p.m0)) + 0 * (-(p.m0 * p.m0)) + (-(1)) * (2 * p.m0) + (-(p.nu)) * (2)) = (2 * p.m0) * (-(p.nu * p.nu)) + (-(2)) * (-(p.m0 * p.m0 * p.m0))
          ring)
      (by show (-(p.m0 * p.m0) + p.m0 * p.nu) * (0 * (-(p.m0 * p.m0 * p.m0 * p.m0)) + 0 * (-(p.m0 * p.m0 * p.m0)) + (1) * (-(p.m0 * p.m0)) + (-(1)) * (p.m0 * p.m0) + (-(p.nu)) * (2 * p.m0) + (-(p.nu * p.nu)) * (2)) = (2 * p.m0) * (-(p.nu * p.nu * p.nu)) + (-(2)) * (-(p.m0 * p.m0 * p.m0 * p.m0))
          ring))

theorem pr_5_5 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨5, by decide⟩) (VV p ⟨5, by decide⟩) l = ab.1 * ZA p ⟨5, by decide⟩ l + ab.2 * ZB p ⟨5, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.m1)) (b := (-(2))) m43 g.d11
    (fin7_all
      (by show (-(p.m1 * p.m1) + p.m1 * p.nu) * (0 * (2)) = (2 * p.m1) * 0 + (-(2)) * 0
          ring)
      (by show (-(p.m1 * p.m1) + p.m1 * p.nu) * (0 * (2 * p.m1) + 0 * (2)) = (2 * p.m1) * (2) + (-(2)) * (2 * p.m1)
          ring)
      (by show (-(p.m1 * p.m1) + p.m1 * p.nu) * (0 * (p.m1 * p.m1) + 0 * (2 * p.m1) + (1) * (2)) = (2 * p.m1) * (p.nu) + (-(2)) * (p.m1 * p.m1)
          ring)
      (by show (-(p.m1 * p.m1) + p.m1 * p.nu) * (0 * (p.m1 * p.m1 * p.m1) + 0 * (p.m1 * p.m1) + (1) * (2 * p.m1) + (p.nu) * (2)) = (2 * p.m1) * (p.nu * p.nu) + (-(2)) * (p.m1 * p.m1 * p.m1)
          ring)
      (by show (-(p.m1 * p.m1) + p.m1 * p.nu) * (0 * (-(p.m1 * p.m1)) + (-(1)) * (2)) = (2 * p.m1) * (-(p.nu)) + (-(2)) * (-(p.m1 * p.m1))
          ring)
      (by show (-(p.m1 * p.m1) + p.m1 * p.nu) * (0 * (-(p.m1 * p.m1 * p.m1)) + 0 * (-(p.m1 * p.m1)) + (-(1)) * (2 * p.m1) + (-(p.nu)) * (2)) = (2 * p.m1) * (-(p.nu * p.nu)) + (-(2)) * (-(p.m1 * p.m1 * p.m1))
          ring)
      (by show (-(p.m1 * p.m1) + p.m1 * p.nu) * (0 * (-(p.m1 * p.m1 * p.m1 * p.m1)) + 0 * (-(p.m1 * p.m1 * p.m1)) + (1) * (-(p.m1 * p.m1)) + (-(1)) * (p.m1 * p.m1) + (-(p.nu)) * (2 * p.m1) + (-(p.nu * p.nu)) * (2)) = (2 * p.m1) * (-(p.nu * p.nu * p.nu)) + (-(2)) * (-(p.m1 * p.m1 * p.m1 * p.m1))
          ring))

theorem pr_5_6 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨5, by decide⟩) (VV p ⟨6, by decide⟩) l = ab.1 * ZA p ⟨5, by decide⟩ l + ab.2 * ZB p ⟨6, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.m2)) (b := (-(2))) m43 g.d12
    (fin7_all
      (by show (-(p.m2 * p.m2) + p.m2 * p.nu) * (0 * (2)) = (2 * p.m2) * 0 + (-(2)) * 0
          ring)
      (by show (-(p.m2 * p.m2) + p.m2 * p.nu) * (0 * (2 * p.m2) + 0 * (2)) = (2 * p.m2) * (2) + (-(2)) * (2 * p.m2)
          ring)
      (by show (-(p.m2 * p.m2) + p.m2 * p.nu) * (0 * (p.m2 * p.m2) + 0 * (2 * p.m2) + (1) * (2)) = (2 * p.m2) * (p.nu) + (-(2)) * (p.m2 * p.m2)
          ring)
      (by show (-(p.m2 * p.m2) + p.m2 * p.nu) * (0 * (p.m2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2) + (1) * (2 * p.m2) + (p.nu) * (2)) = (2 * p.m2) * (p.nu * p.nu) + (-(2)) * (p.m2 * p.m2 * p.m2)
          ring)
      (by show (-(p.m2 * p.m2) + p.m2 * p.nu) * (0 * (-(p.m2 * p.m2)) + (-(1)) * (2)) = (2 * p.m2) * (-(p.nu)) + (-(2)) * (-(p.m2 * p.m2))
          ring)
      (by show (-(p.m2 * p.m2) + p.m2 * p.nu) * (0 * (-(p.m2 * p.m2 * p.m2)) + 0 * (-(p.m2 * p.m2)) + (-(1)) * (2 * p.m2) + (-(p.nu)) * (2)) = (2 * p.m2) * (-(p.nu * p.nu)) + (-(2)) * (-(p.m2 * p.m2 * p.m2))
          ring)
      (by show (-(p.m2 * p.m2) + p.m2 * p.nu) * (0 * (-(p.m2 * p.m2 * p.m2 * p.m2)) + 0 * (-(p.m2 * p.m2 * p.m2)) + (1) * (-(p.m2 * p.m2)) + (-(1)) * (p.m2 * p.m2) + (-(p.nu)) * (2 * p.m2) + (-(p.nu * p.nu)) * (2)) = (2 * p.m2) * (-(p.nu * p.nu * p.nu)) + (-(2)) * (-(p.m2 * p.m2 * p.m2 * p.m2))
          ring))

theorem pr_6_0 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨6, by decide⟩) (VV p ⟨0, by decide⟩) l = ab.1 * ZA p ⟨6, by decide⟩ l + ab.2 * ZB p ⟨0, by decide⟩ l :=
  incl_of_scaled (a := (1)) (b := 0) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * (1)) = (1) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * (1)) = (1) * 0 + 0 * (1)
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + 0 * (1)) = (1) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + 0 * 0 + (1) * (1)) = (1) * (1) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * (1)) = (1) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + 0 * 0 + 0 * (1)) = (1) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * (1)) = (1) * 0 + 0 * 0
          ring))

theorem pr_6_1 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨6, by decide⟩) (VV p ⟨1, by decide⟩) l = ab.1 * ZA p ⟨6, by decide⟩ l + ab.2 * ZB p ⟨1, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (1)
          ring)
      (by show (1) * (0 * (p.b0) + 0 * (1) + 0 * 0 + (1) * 0) = 0 * (1) + 0 * (p.b0)
          ring)
      (by show (1) * (0 * (1) + 0 * 0) = 0 * 0 + 0 * (1)
          ring)
      (by show (1) * (0 * (p.b0) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (p.b0)
          ring)
      (by show (1) * (0 * (p.b0 * p.b0) + 0 * (p.b0) + 0 * (1) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (p.b0 * p.b0)
          ring))

theorem pr_6_2 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨6, by decide⟩) (VV p ⟨2, by decide⟩) l = ab.1 * ZA p ⟨6, by decide⟩ l + ab.2 * ZB p ⟨2, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (1)
          ring)
      (by show (1) * (0 * (p.b1) + 0 * (1) + 0 * 0 + (1) * 0) = 0 * (1) + 0 * (p.b1)
          ring)
      (by show (1) * (0 * (1) + 0 * 0) = 0 * 0 + 0 * (1)
          ring)
      (by show (1) * (0 * (p.b1) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (p.b1)
          ring)
      (by show (1) * (0 * (p.b1 * p.b1) + 0 * (p.b1) + 0 * (1) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (p.b1 * p.b1)
          ring))

theorem pr_6_3 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨6, by decide⟩) (VV p ⟨3, by decide⟩) l = ab.1 * ZA p ⟨6, by decide⟩ l + ab.2 * ZB p ⟨3, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + 0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + 0 * 0 + (1) * 0) = 0 * (1) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + 0 * 0 + 0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (1)
          ring))

theorem pr_6_4 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨6, by decide⟩) (VV p ⟨4, by decide⟩) l = ab.1 * ZA p ⟨6, by decide⟩ l + ab.2 * ZB p ⟨4, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := 0) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * (2)) = (2) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * (2 * p.m0) + 0 * (2)) = (2) * 0 + 0 * (2 * p.m0)
          ring)
      (by show (1) * (0 * (p.m0 * p.m0) + 0 * (2 * p.m0) + 0 * (2)) = (2) * 0 + 0 * (p.m0 * p.m0)
          ring)
      (by show (1) * (0 * (p.m0 * p.m0 * p.m0) + 0 * (p.m0 * p.m0) + 0 * (2 * p.m0) + (1) * (2)) = (2) * (1) + 0 * (p.m0 * p.m0 * p.m0)
          ring)
      (by show (1) * (0 * (-(p.m0 * p.m0)) + 0 * (2)) = (2) * 0 + 0 * (-(p.m0 * p.m0))
          ring)
      (by show (1) * (0 * (-(p.m0 * p.m0 * p.m0)) + 0 * (-(p.m0 * p.m0)) + 0 * (2 * p.m0) + 0 * (2)) = (2) * 0 + 0 * (-(p.m0 * p.m0 * p.m0))
          ring)
      (by show (1) * (0 * (-(p.m0 * p.m0 * p.m0 * p.m0)) + 0 * (-(p.m0 * p.m0 * p.m0)) + 0 * (-(p.m0 * p.m0)) + 0 * (p.m0 * p.m0) + 0 * (2 * p.m0) + 0 * (2)) = (2) * 0 + 0 * (-(p.m0 * p.m0 * p.m0 * p.m0))
          ring))

theorem pr_6_5 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨6, by decide⟩) (VV p ⟨5, by decide⟩) l = ab.1 * ZA p ⟨6, by decide⟩ l + ab.2 * ZB p ⟨5, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := 0) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * (2)) = (2) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * (2 * p.m1) + 0 * (2)) = (2) * 0 + 0 * (2 * p.m1)
          ring)
      (by show (1) * (0 * (p.m1 * p.m1) + 0 * (2 * p.m1) + 0 * (2)) = (2) * 0 + 0 * (p.m1 * p.m1)
          ring)
      (by show (1) * (0 * (p.m1 * p.m1 * p.m1) + 0 * (p.m1 * p.m1) + 0 * (2 * p.m1) + (1) * (2)) = (2) * (1) + 0 * (p.m1 * p.m1 * p.m1)
          ring)
      (by show (1) * (0 * (-(p.m1 * p.m1)) + 0 * (2)) = (2) * 0 + 0 * (-(p.m1 * p.m1))
          ring)
      (by show (1) * (0 * (-(p.m1 * p.m1 * p.m1)) + 0 * (-(p.m1 * p.m1)) + 0 * (2 * p.m1) + 0 * (2)) = (2) * 0 + 0 * (-(p.m1 * p.m1 * p.m1))
          ring)
      (by show (1) * (0 * (-(p.m1 * p.m1 * p.m1 * p.m1)) + 0 * (-(p.m1 * p.m1 * p.m1)) + 0 * (-(p.m1 * p.m1)) + 0 * (p.m1 * p.m1) + 0 * (2 * p.m1) + 0 * (2)) = (2) * 0 + 0 * (-(p.m1 * p.m1 * p.m1 * p.m1))
          ring))

theorem pr_6_6 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p ⟨6, by decide⟩) (VV p ⟨6, by decide⟩) l = ab.1 * ZA p ⟨6, by decide⟩ l + ab.2 * ZB p ⟨6, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := 0) m43 one_ne'
    (fin7_all
      (by show (1) * (0 * (2)) = (2) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * (2 * p.m2) + 0 * (2)) = (2) * 0 + 0 * (2 * p.m2)
          ring)
      (by show (1) * (0 * (p.m2 * p.m2) + 0 * (2 * p.m2) + 0 * (2)) = (2) * 0 + 0 * (p.m2 * p.m2)
          ring)
      (by show (1) * (0 * (p.m2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2) + 0 * (2 * p.m2) + (1) * (2)) = (2) * (1) + 0 * (p.m2 * p.m2 * p.m2)
          ring)
      (by show (1) * (0 * (-(p.m2 * p.m2)) + 0 * (2)) = (2) * 0 + 0 * (-(p.m2 * p.m2))
          ring)
      (by show (1) * (0 * (-(p.m2 * p.m2 * p.m2)) + 0 * (-(p.m2 * p.m2)) + 0 * (2 * p.m2) + 0 * (2)) = (2) * 0 + 0 * (-(p.m2 * p.m2 * p.m2))
          ring)
      (by show (1) * (0 * (-(p.m2 * p.m2 * p.m2 * p.m2)) + 0 * (-(p.m2 * p.m2 * p.m2)) + 0 * (-(p.m2 * p.m2)) + 0 * (p.m2 * p.m2) + 0 * (2 * p.m2) + 0 * (2)) = (2) * 0 + 0 * (-(p.m2 * p.m2 * p.m2 * p.m2))
          ring))

theorem pairs (p : Prm K) (g : Good p) :
    ∀ i j, ∃ ab : K × K, ∀ l, bil (jTK K 4 3) (UU p i) (VV p j) l = ab.1 * ZA p i l + ab.2 * ZB p j l :=
  fin7_all
    (fin7_all (pr_0_0 p g) (pr_0_1 p g) (pr_0_2 p g) (pr_0_3 p g) (pr_0_4 p g) (pr_0_5 p g) (pr_0_6 p g))
    (fin7_all (pr_1_0 p g) (pr_1_1 p g) (pr_1_2 p g) (pr_1_3 p g) (pr_1_4 p g) (pr_1_5 p g) (pr_1_6 p g))
    (fin7_all (pr_2_0 p g) (pr_2_1 p g) (pr_2_2 p g) (pr_2_3 p g) (pr_2_4 p g) (pr_2_5 p g) (pr_2_6 p g))
    (fin7_all (pr_3_0 p g) (pr_3_1 p g) (pr_3_2 p g) (pr_3_3 p g) (pr_3_4 p g) (pr_3_5 p g) (pr_3_6 p g))
    (fin7_all (pr_4_0 p g) (pr_4_1 p g) (pr_4_2 p g) (pr_4_3 p g) (pr_4_4 p g) (pr_4_5 p g) (pr_4_6 p g))
    (fin7_all (pr_5_0 p g) (pr_5_1 p g) (pr_5_2 p g) (pr_5_3 p g) (pr_5_4 p g) (pr_5_5 p g) (pr_5_6 p g))
    (fin7_all (pr_6_0 p g) (pr_6_1 p g) (pr_6_2 p g) (pr_6_3 p g) (pr_6_4 p g) (pr_6_5 p g) (pr_6_6 p g))

theorem upper (p : Prm K) (g : Good p) : LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K 4 3)) 14 :=
  config_rank (jTK K 4 3) (UU p) (VV p) (ZA p) (ZB p) (spanU p g) (spanV p g) (pairs p g)

def mkP (q : Fin 5 → K) : Prm K :=
  ⟨q ⟨0, by decide⟩, q ⟨1, by decide⟩, q ⟨2, by decide⟩, q ⟨3, by decide⟩, q ⟨4, by decide⟩, (q ⟨0, by decide⟩ - q ⟨3, by decide⟩), (q ⟨1, by decide⟩ - q ⟨3, by decide⟩), (q ⟨2, by decide⟩ - q ⟨3, by decide⟩), (q ⟨4, by decide⟩ - q ⟨3, by decide⟩)⟩

theorem good (h2 : (2 : K) ≠ 0) (q : Fin 5 → K) (hq : ∀ i j, q i = q j → i = j) : Good (mkP q) :=
  { h2 := h2,
    d0 := ne_zero_of_eq (show (q ⟨0, by decide⟩ - q ⟨3, by decide⟩) = (q ⟨0, by decide⟩ - q ⟨3, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨0, by decide⟩ ⟨3, by decide⟩ rfl)),
    d1 := ne_zero_of_eq (show (q ⟨0, by decide⟩ - q ⟨4, by decide⟩) = (q ⟨0, by decide⟩ - q ⟨4, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨0, by decide⟩ ⟨4, by decide⟩ rfl)),
    d2 := ne_zero_of_eq (show ((q ⟨0, by decide⟩ - q ⟨3, by decide⟩)) = (q ⟨0, by decide⟩ - q ⟨3, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨0, by decide⟩ ⟨3, by decide⟩ rfl)),
    d3 := ne_zero_of_eq (show ((q ⟨1, by decide⟩ - q ⟨3, by decide⟩)) = (q ⟨1, by decide⟩ - q ⟨3, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨1, by decide⟩ ⟨3, by decide⟩ rfl)),
    d4 := ne_zero_of_eq (show ((q ⟨2, by decide⟩ - q ⟨3, by decide⟩)) = (q ⟨2, by decide⟩ - q ⟨3, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨2, by decide⟩ ⟨3, by decide⟩ rfl)),
    d5 := ne_zero_of_eq (show (q ⟨1, by decide⟩ - q ⟨3, by decide⟩) = (q ⟨1, by decide⟩ - q ⟨3, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨1, by decide⟩ ⟨3, by decide⟩ rfl)),
    d6 := ne_zero_of_eq (show (q ⟨1, by decide⟩ - q ⟨4, by decide⟩) = (q ⟨1, by decide⟩ - q ⟨4, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨1, by decide⟩ ⟨4, by decide⟩ rfl)),
    d7 := ne_zero_of_eq (show (q ⟨2, by decide⟩ - q ⟨3, by decide⟩) = (q ⟨2, by decide⟩ - q ⟨3, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨2, by decide⟩ ⟨3, by decide⟩ rfl)),
    d8 := ne_zero_of_eq (show (q ⟨2, by decide⟩ - q ⟨4, by decide⟩) = (q ⟨2, by decide⟩ - q ⟨4, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨2, by decide⟩ ⟨4, by decide⟩ rfl)),
    d9 := ne_zero_of_eq (show ((q ⟨4, by decide⟩ - q ⟨3, by decide⟩)) = (q ⟨4, by decide⟩ - q ⟨3, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨4, by decide⟩ ⟨3, by decide⟩ rfl)),
    d10 := ne_zero_of_eq (show (-((q ⟨0, by decide⟩ - q ⟨3, by decide⟩) * (q ⟨0, by decide⟩ - q ⟨3, by decide⟩)) + (q ⟨0, by decide⟩ - q ⟨3, by decide⟩) * (q ⟨4, by decide⟩ - q ⟨3, by decide⟩)) = (q ⟨0, by decide⟩ - q ⟨3, by decide⟩) * (q ⟨4, by decide⟩ - q ⟨0, by decide⟩) by ring) (fmul_ne_zero (fsub_ne_zero (qne hq ⟨0, by decide⟩ ⟨3, by decide⟩ rfl)) (fsub_ne_zero (qne hq ⟨4, by decide⟩ ⟨0, by decide⟩ rfl))),
    d11 := ne_zero_of_eq (show (-((q ⟨1, by decide⟩ - q ⟨3, by decide⟩) * (q ⟨1, by decide⟩ - q ⟨3, by decide⟩)) + (q ⟨1, by decide⟩ - q ⟨3, by decide⟩) * (q ⟨4, by decide⟩ - q ⟨3, by decide⟩)) = (q ⟨1, by decide⟩ - q ⟨3, by decide⟩) * (q ⟨4, by decide⟩ - q ⟨1, by decide⟩) by ring) (fmul_ne_zero (fsub_ne_zero (qne hq ⟨1, by decide⟩ ⟨3, by decide⟩ rfl)) (fsub_ne_zero (qne hq ⟨4, by decide⟩ ⟨1, by decide⟩ rfl))),
    d12 := ne_zero_of_eq (show (-((q ⟨2, by decide⟩ - q ⟨3, by decide⟩) * (q ⟨2, by decide⟩ - q ⟨3, by decide⟩)) + (q ⟨2, by decide⟩ - q ⟨3, by decide⟩) * (q ⟨4, by decide⟩ - q ⟨3, by decide⟩)) = (q ⟨2, by decide⟩ - q ⟨3, by decide⟩) * (q ⟨4, by decide⟩ - q ⟨2, by decide⟩) by ring) (fmul_ne_zero (fsub_ne_zero (qne hq ⟨2, by decide⟩ ⟨3, by decide⟩ rfl)) (fsub_ne_zero (qne hq ⟨4, by decide⟩ ⟨2, by decide⟩ rfl))),
    d13 := ne_zero_of_eq (show (-(q ⟨0, by decide⟩) + q ⟨1, by decide⟩) = (q ⟨1, by decide⟩ - q ⟨0, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨1, by decide⟩ ⟨0, by decide⟩ rfl)),
    d14 := ne_zero_of_eq (show (-(q ⟨0, by decide⟩) + q ⟨2, by decide⟩) = (q ⟨2, by decide⟩ - q ⟨0, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨2, by decide⟩ ⟨0, by decide⟩ rfl)),
    d15 := ne_zero_of_eq (show (-(q ⟨1, by decide⟩) + q ⟨2, by decide⟩) = (q ⟨2, by decide⟩ - q ⟨1, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨2, by decide⟩ ⟨1, by decide⟩ rfl)),
    d16 := ne_zero_of_eq (show (-(q ⟨3, by decide⟩) + q ⟨4, by decide⟩) = (q ⟨4, by decide⟩ - q ⟨3, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨4, by decide⟩ ⟨3, by decide⟩ rfl)),
    d17 := ne_zero_of_eq (show (-((q ⟨0, by decide⟩ - q ⟨3, by decide⟩)) + (q ⟨1, by decide⟩ - q ⟨3, by decide⟩)) = (q ⟨1, by decide⟩ - q ⟨0, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨1, by decide⟩ ⟨0, by decide⟩ rfl)),
    d18 := ne_zero_of_eq (show (-((q ⟨0, by decide⟩ - q ⟨3, by decide⟩)) + (q ⟨2, by decide⟩ - q ⟨3, by decide⟩)) = (q ⟨2, by decide⟩ - q ⟨0, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨2, by decide⟩ ⟨0, by decide⟩ rfl)),
    d19 := ne_zero_of_eq (show (-((q ⟨1, by decide⟩ - q ⟨3, by decide⟩)) + (q ⟨2, by decide⟩ - q ⟨3, by decide⟩)) = (q ⟨2, by decide⟩ - q ⟨1, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨2, by decide⟩ ⟨1, by decide⟩ rfl)) }

end

end LocalAlgebraRank.J4k.G43
