import LocalAlgebraRank.J4k.Mul44

/-!
# `LocalAlgebraRank.J4k.Up44`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 0
set_option synthInstance.maxSize 8192

namespace LocalAlgebraRank.J4k.G44
open LocalAlgebraRank.Foundations LocalAlgebraRank.J4k

structure Prm (K : Type) where
  t0 : K
  t1 : K
  t2 : K
  t3 : K
  s0 : K
  s1 : K
  s2 : K
  r0 : K
  r1 : K
  m0 : K
  m1 : K
  m2 : K

section
variable {K : Type} [LocalAlgebraRank.Js2.Field' K]

structure Good (p : Prm K) : Prop where
  h2 : (2 : K) ≠ 0
  d0 : (p.m0) ≠ 0
  d1 : (p.m1) ≠ 0
  d2 : (p.m2) ≠ 0
  d3 : (p.t0 - p.s0) ≠ 0
  d4 : (p.t0 - p.s1) ≠ 0
  d5 : (p.t0 - p.s2) ≠ 0
  d6 : (p.t1 - p.s0) ≠ 0
  d7 : (p.t1 - p.s1) ≠ 0
  d8 : (p.t1 - p.s2) ≠ 0
  d9 : (p.t2 - p.s0) ≠ 0
  d10 : (p.t2 - p.s1) ≠ 0
  d11 : (p.t2 - p.s2) ≠ 0
  d12 : (p.t3 - p.s0) ≠ 0
  d13 : (p.t3 - p.s1) ≠ 0
  d14 : (p.t3 - p.s2) ≠ 0
  d15 : (p.r0 - 2) ≠ 0
  d16 : (-(p.r0 * p.m0) + p.m0 * p.m0 + 2 * p.m0) ≠ 0
  d17 : (-(p.r0 * p.m1) + p.m1 * p.m1 + 2 * p.m1) ≠ 0
  d18 : (-(p.r0 * p.m2) + p.m2 * p.m2 + 2 * p.m2) ≠ 0
  d19 : (p.r1 - 2) ≠ 0
  d20 : (-(p.r1 * p.m0) + p.m0 * p.m0 + 2 * p.m0) ≠ 0
  d21 : (-(p.r1 * p.m1) + p.m1 * p.m1 + 2 * p.m1) ≠ 0
  d22 : (-(p.r1 * p.m2) + p.m2 * p.m2 + 2 * p.m2) ≠ 0
  d23 : (-(p.t0) + p.t1) ≠ 0
  d24 : (-(p.t0) + p.t2) ≠ 0
  d25 : (-(p.t0) + p.t3) ≠ 0
  d26 : (-(p.t1) + p.t2) ≠ 0
  d27 : (-(p.t1) + p.t3) ≠ 0
  d28 : (-(p.t2) + p.t3) ≠ 0
  d29 : (-(p.r0) + p.r1) ≠ 0
  d30 : (-(p.s0) + p.s1) ≠ 0
  d31 : (-(p.s0) + p.s2) ≠ 0
  d32 : (-(p.s1) + p.s2) ≠ 0
  d33 : (-(p.m0) + p.m1) ≠ 0
  d34 : (-(p.m0) + p.m2) ≠ 0
  d35 : (-(p.m1) + p.m2) ≠ 0

def u0 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then (1) else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

def u1 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    (1)

def u2 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2) else
    if l.val = 2 then (p.t0 + 2) else
    if l.val = 3 then (p.t0 * p.t0 + 2 * p.t0) else
    if l.val = 4 then (-(p.t0)) else
    if l.val = 5 then (-(p.t0 * p.t0) - 2 * p.t0) else
    if l.val = 6 then (-(p.t0 * p.t0 * p.t0) - 3 * p.t0 * p.t0 - 2 * p.t0) else
    (-(p.t0 * p.t0 * p.t0 * p.t0) - 4 * p.t0 * p.t0 * p.t0 - 4 * p.t0 * p.t0)

def u3 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2) else
    if l.val = 2 then (p.t1 + 2) else
    if l.val = 3 then (p.t1 * p.t1 + 2 * p.t1) else
    if l.val = 4 then (-(p.t1)) else
    if l.val = 5 then (-(p.t1 * p.t1) - 2 * p.t1) else
    if l.val = 6 then (-(p.t1 * p.t1 * p.t1) - 3 * p.t1 * p.t1 - 2 * p.t1) else
    (-(p.t1 * p.t1 * p.t1 * p.t1) - 4 * p.t1 * p.t1 * p.t1 - 4 * p.t1 * p.t1)

def u4 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2) else
    if l.val = 2 then (p.t2 + 2) else
    if l.val = 3 then (p.t2 * p.t2 + 2 * p.t2) else
    if l.val = 4 then (-(p.t2)) else
    if l.val = 5 then (-(p.t2 * p.t2) - 2 * p.t2) else
    if l.val = 6 then (-(p.t2 * p.t2 * p.t2) - 3 * p.t2 * p.t2 - 2 * p.t2) else
    (-(p.t2 * p.t2 * p.t2 * p.t2) - 4 * p.t2 * p.t2 * p.t2 - 4 * p.t2 * p.t2)

def u5 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2) else
    if l.val = 2 then (p.t3 + 2) else
    if l.val = 3 then (p.t3 * p.t3 + 2 * p.t3) else
    if l.val = 4 then (-(p.t3)) else
    if l.val = 5 then (-(p.t3 * p.t3) - 2 * p.t3) else
    if l.val = 6 then (-(p.t3 * p.t3 * p.t3) - 3 * p.t3 * p.t3 - 2 * p.t3) else
    (-(p.t3 * p.t3 * p.t3 * p.t3) - 4 * p.t3 * p.t3 * p.t3 - 4 * p.t3 * p.t3)

def u6 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.r0) else
    if l.val = 4 then (1) else
    if l.val = 5 then (p.r0) else
    if l.val = 6 then (p.r0 * p.r0 - p.r0) else
    (p.r0 * p.r0 * p.r0 - 2 * p.r0 * p.r0)

def u7 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.r1) else
    if l.val = 4 then (1) else
    if l.val = 5 then (p.r1) else
    if l.val = 6 then (p.r1 * p.r1 - p.r1) else
    (p.r1 * p.r1 * p.r1 - 2 * p.r1 * p.r1)

def z1_0 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then (1) else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

def z1_1 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    (1)

def z1_2 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.t0) else
    if l.val = 4 then (-(1)) else
    if l.val = 5 then (-(p.t0)) else
    if l.val = 6 then (-(p.t0 * p.t0) - p.t0) else
    (-(p.t0 * p.t0 * p.t0) - 2 * p.t0 * p.t0)

def z1_3 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.t1) else
    if l.val = 4 then (-(1)) else
    if l.val = 5 then (-(p.t1)) else
    if l.val = 6 then (-(p.t1 * p.t1) - p.t1) else
    (-(p.t1 * p.t1 * p.t1) - 2 * p.t1 * p.t1)

def z1_4 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.t2) else
    if l.val = 4 then (-(1)) else
    if l.val = 5 then (-(p.t2)) else
    if l.val = 6 then (-(p.t2 * p.t2) - p.t2) else
    (-(p.t2 * p.t2 * p.t2) - 2 * p.t2 * p.t2)

def z1_5 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.t3) else
    if l.val = 4 then (-(1)) else
    if l.val = 5 then (-(p.t3)) else
    if l.val = 6 then (-(p.t3 * p.t3) - p.t3) else
    (-(p.t3 * p.t3 * p.t3) - 2 * p.t3 * p.t3)

def z1_6 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2) else
    if l.val = 2 then (p.r0 - 2) else
    if l.val = 3 then (p.r0 * p.r0 - 2 * p.r0) else
    if l.val = 4 then (p.r0) else
    if l.val = 5 then (p.r0 * p.r0 - 2 * p.r0) else
    if l.val = 6 then (p.r0 * p.r0 * p.r0 - 3 * p.r0 * p.r0 + 2 * p.r0) else
    (p.r0 * p.r0 * p.r0 * p.r0 - 4 * p.r0 * p.r0 * p.r0 + 4 * p.r0 * p.r0)

def z1_7 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2) else
    if l.val = 2 then (p.r1 - 2) else
    if l.val = 3 then (p.r1 * p.r1 - 2 * p.r1) else
    if l.val = 4 then (p.r1) else
    if l.val = 5 then (p.r1 * p.r1 - 2 * p.r1) else
    if l.val = 6 then (p.r1 * p.r1 * p.r1 - 3 * p.r1 * p.r1 + 2 * p.r1) else
    (p.r1 * p.r1 * p.r1 * p.r1 - 4 * p.r1 * p.r1 * p.r1 + 4 * p.r1 * p.r1)

def v0 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then (1) else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

def v1 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    (1)

def v2 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then (2) else
    if l.val = 1 then (2 * p.m0) else
    if l.val = 2 then (p.m0 * p.m0) else
    if l.val = 3 then (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) else
    if l.val = 4 then (p.m0 * p.m0 + 2 * p.m0) else
    if l.val = 5 then (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) else
    if l.val = 6 then (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) else
    (p.m0 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0)

def v3 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then (2) else
    if l.val = 1 then (2 * p.m1) else
    if l.val = 2 then (p.m1 * p.m1) else
    if l.val = 3 then (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) else
    if l.val = 4 then (p.m1 * p.m1 + 2 * p.m1) else
    if l.val = 5 then (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) else
    if l.val = 6 then (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) else
    (p.m1 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1)

def v4 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then (2) else
    if l.val = 1 then (2 * p.m2) else
    if l.val = 2 then (p.m2 * p.m2) else
    if l.val = 3 then (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) else
    if l.val = 4 then (p.m2 * p.m2 + 2 * p.m2) else
    if l.val = 5 then (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) else
    if l.val = 6 then (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) else
    (p.m2 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2)

def v5 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.s0) else
    if l.val = 4 then (-(1)) else
    if l.val = 5 then (-(p.s0)) else
    if l.val = 6 then (-(p.s0 * p.s0) - p.s0) else
    (-(p.s0 * p.s0 * p.s0) - 2 * p.s0 * p.s0)

def v6 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.s1) else
    if l.val = 4 then (-(1)) else
    if l.val = 5 then (-(p.s1)) else
    if l.val = 6 then (-(p.s1 * p.s1) - p.s1) else
    (-(p.s1 * p.s1 * p.s1) - 2 * p.s1 * p.s1)

def v7 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.s2) else
    if l.val = 4 then (-(1)) else
    if l.val = 5 then (-(p.s2)) else
    if l.val = 6 then (-(p.s2 * p.s2) - p.s2) else
    (-(p.s2 * p.s2 * p.s2) - 2 * p.s2 * p.s2)

def z2_0 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (1) else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then (1) else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

def z2_1 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    (1)

def z2_2 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2 * p.m0) else
    if l.val = 2 then (p.m0 * p.m0) else
    if l.val = 3 then (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) else
    if l.val = 4 then (p.m0 * p.m0 + 2 * p.m0) else
    if l.val = 5 then (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) else
    if l.val = 6 then (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) else
    (p.m0 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0)

def z2_3 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2 * p.m1) else
    if l.val = 2 then (p.m1 * p.m1) else
    if l.val = 3 then (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) else
    if l.val = 4 then (p.m1 * p.m1 + 2 * p.m1) else
    if l.val = 5 then (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) else
    if l.val = 6 then (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) else
    (p.m1 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1)

def z2_4 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2 * p.m2) else
    if l.val = 2 then (p.m2 * p.m2) else
    if l.val = 3 then (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) else
    if l.val = 4 then (p.m2 * p.m2 + 2 * p.m2) else
    if l.val = 5 then (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) else
    if l.val = 6 then (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) else
    (p.m2 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2)

def z2_5 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.s0) else
    if l.val = 4 then (-(1)) else
    if l.val = 5 then (-(p.s0)) else
    if l.val = 6 then (-(p.s0 * p.s0) - p.s0) else
    (-(p.s0 * p.s0 * p.s0) - 2 * p.s0 * p.s0)

def z2_6 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.s1) else
    if l.val = 4 then (-(1)) else
    if l.val = 5 then (-(p.s1)) else
    if l.val = 6 then (-(p.s1 * p.s1) - p.s1) else
    (-(p.s1 * p.s1 * p.s1) - 2 * p.s1 * p.s1)

def z2_7 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.s2) else
    if l.val = 4 then (-(1)) else
    if l.val = 5 then (-(p.s2)) else
    if l.val = 6 then (-(p.s2 * p.s2) - p.s2) else
    (-(p.s2 * p.s2 * p.s2) - 2 * p.s2 * p.s2)

def UU (p : Prm K) : Fin 8 → Fin 8 → K := fun i =>
    if i.val = 0 then u0 p else
    if i.val = 1 then u1 p else
    if i.val = 2 then u2 p else
    if i.val = 3 then u3 p else
    if i.val = 4 then u4 p else
    if i.val = 5 then u5 p else
    if i.val = 6 then u6 p else
    u7 p

def ZA (p : Prm K) : Fin 8 → Fin 8 → K := fun i =>
    if i.val = 0 then z1_0 p else
    if i.val = 1 then z1_1 p else
    if i.val = 2 then z1_2 p else
    if i.val = 3 then z1_3 p else
    if i.val = 4 then z1_4 p else
    if i.val = 5 then z1_5 p else
    if i.val = 6 then z1_6 p else
    z1_7 p

def VV (p : Prm K) : Fin 8 → Fin 8 → K := fun i =>
    if i.val = 0 then v0 p else
    if i.val = 1 then v1 p else
    if i.val = 2 then v2 p else
    if i.val = 3 then v3 p else
    if i.val = 4 then v4 p else
    if i.val = 5 then v5 p else
    if i.val = 6 then v6 p else
    v7 p

def ZB (p : Prm K) : Fin 8 → Fin 8 → K := fun i =>
    if i.val = 0 then z2_0 p else
    if i.val = 1 then z2_1 p else
    if i.val = 2 then z2_2 p else
    if i.val = 3 then z2_3 p else
    if i.val = 4 then z2_4 p else
    if i.val = 5 then z2_5 p else
    if i.val = 6 then z2_6 p else
    z2_7 p

def su_g01 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.t0 + p.t1 + 2) else
    if l.val = 4 then (-(1)) else
    if l.val = 5 then (-(p.t0) - p.t1 - 2) else
    if l.val = 6 then (-(p.t0 * p.t0) - p.t0 * p.t1 - 3 * p.t0 - p.t1 * p.t1 - 3 * p.t1 - 2) else
    (-(4 * p.t0 * p.t0) - 4 * p.t0 * p.t1 - 4 * p.t0 - 4 * p.t1 * p.t1 - 4 * p.t1)

theorem spu_g01 (p : Prm K) (g : Good p) : InSp (UU p) (su_g01 p) :=
  insp6 (insp_basis (UU p) ⟨3, by decide⟩) (insp_basis (UU p) ⟨2, by decide⟩) (insp_basis (UU p) ⟨1, by decide⟩) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(1)) (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t1 * p.t1 * p.t1 * p.t1) 0 0 0 g.d23
    (fin8_all
      (by show (-(p.t0) + p.t1) * 0 = (1) * 0 + (-(1)) * 0 + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t1 * p.t1 * p.t1 * p.t1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t0) + p.t1) * 0 = (1) * (2) + (-(1)) * (2) + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t1 * p.t1 * p.t1 * p.t1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t0) + p.t1) * (1) = (1) * (p.t1 + 2) + (-(1)) * (p.t0 + 2) + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t1 * p.t1 * p.t1 * p.t1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t0) + p.t1) * (p.t0 + p.t1 + 2) = (1) * (p.t1 * p.t1 + 2 * p.t1) + (-(1)) * (p.t0 * p.t0 + 2 * p.t0) + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t1 * p.t1 * p.t1 * p.t1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t0) + p.t1) * (-(1)) = (1) * (-(p.t1)) + (-(1)) * (-(p.t0)) + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t1 * p.t1 * p.t1 * p.t1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t0) + p.t1) * (-(p.t0) - p.t1 - 2) = (1) * (-(p.t1 * p.t1) - 2 * p.t1) + (-(1)) * (-(p.t0 * p.t0) - 2 * p.t0) + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t1 * p.t1 * p.t1 * p.t1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t0) + p.t1) * (-(p.t0 * p.t0) - p.t0 * p.t1 - 3 * p.t0 - p.t1 * p.t1 - 3 * p.t1 - 2) = (1) * (-(p.t1 * p.t1 * p.t1) - 3 * p.t1 * p.t1 - 2 * p.t1) + (-(1)) * (-(p.t0 * p.t0 * p.t0) - 3 * p.t0 * p.t0 - 2 * p.t0) + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t1 * p.t1 * p.t1 * p.t1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t0) + p.t1) * (-(4 * p.t0 * p.t0) - 4 * p.t0 * p.t1 - 4 * p.t0 - 4 * p.t1 * p.t1 - 4 * p.t1) = (1) * (-(p.t1 * p.t1 * p.t1 * p.t1) - 4 * p.t1 * p.t1 * p.t1 - 4 * p.t1 * p.t1) + (-(1)) * (-(p.t0 * p.t0 * p.t0 * p.t0) - 4 * p.t0 * p.t0 * p.t0 - 4 * p.t0 * p.t0) + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t1 * p.t1 * p.t1 * p.t1) * (1) + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_g02 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.t0 + p.t2 + 2) else
    if l.val = 4 then (-(1)) else
    if l.val = 5 then (-(p.t0) - p.t2 - 2) else
    if l.val = 6 then (-(p.t0 * p.t0) - p.t0 * p.t2 - 3 * p.t0 - p.t2 * p.t2 - 3 * p.t2 - 2) else
    (-(4 * p.t0 * p.t0) - 4 * p.t0 * p.t2 - 4 * p.t0 - 4 * p.t2 * p.t2 - 4 * p.t2)

theorem spu_g02 (p : Prm K) (g : Good p) : InSp (UU p) (su_g02 p) :=
  insp6 (insp_basis (UU p) ⟨4, by decide⟩) (insp_basis (UU p) ⟨2, by decide⟩) (insp_basis (UU p) ⟨1, by decide⟩) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(1)) (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t2 * p.t2 * p.t2 * p.t2) 0 0 0 g.d24
    (fin8_all
      (by show (-(p.t0) + p.t2) * 0 = (1) * 0 + (-(1)) * 0 + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t2 * p.t2 * p.t2 * p.t2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t0) + p.t2) * 0 = (1) * (2) + (-(1)) * (2) + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t2 * p.t2 * p.t2 * p.t2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t0) + p.t2) * (1) = (1) * (p.t2 + 2) + (-(1)) * (p.t0 + 2) + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t2 * p.t2 * p.t2 * p.t2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t0) + p.t2) * (p.t0 + p.t2 + 2) = (1) * (p.t2 * p.t2 + 2 * p.t2) + (-(1)) * (p.t0 * p.t0 + 2 * p.t0) + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t2 * p.t2 * p.t2 * p.t2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t0) + p.t2) * (-(1)) = (1) * (-(p.t2)) + (-(1)) * (-(p.t0)) + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t2 * p.t2 * p.t2 * p.t2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t0) + p.t2) * (-(p.t0) - p.t2 - 2) = (1) * (-(p.t2 * p.t2) - 2 * p.t2) + (-(1)) * (-(p.t0 * p.t0) - 2 * p.t0) + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t2 * p.t2 * p.t2 * p.t2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t0) + p.t2) * (-(p.t0 * p.t0) - p.t0 * p.t2 - 3 * p.t0 - p.t2 * p.t2 - 3 * p.t2 - 2) = (1) * (-(p.t2 * p.t2 * p.t2) - 3 * p.t2 * p.t2 - 2 * p.t2) + (-(1)) * (-(p.t0 * p.t0 * p.t0) - 3 * p.t0 * p.t0 - 2 * p.t0) + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t2 * p.t2 * p.t2 * p.t2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t0) + p.t2) * (-(4 * p.t0 * p.t0) - 4 * p.t0 * p.t2 - 4 * p.t0 - 4 * p.t2 * p.t2 - 4 * p.t2) = (1) * (-(p.t2 * p.t2 * p.t2 * p.t2) - 4 * p.t2 * p.t2 * p.t2 - 4 * p.t2 * p.t2) + (-(1)) * (-(p.t0 * p.t0 * p.t0 * p.t0) - 4 * p.t0 * p.t0 * p.t0 - 4 * p.t0 * p.t0) + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t2 * p.t2 * p.t2 * p.t2) * (1) + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_g03 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (p.t0 + p.t3 + 2) else
    if l.val = 4 then (-(1)) else
    if l.val = 5 then (-(p.t0) - p.t3 - 2) else
    if l.val = 6 then (-(p.t0 * p.t0) - p.t0 * p.t3 - 3 * p.t0 - p.t3 * p.t3 - 3 * p.t3 - 2) else
    (-(4 * p.t0 * p.t0) - 4 * p.t0 * p.t3 - 4 * p.t0 - 4 * p.t3 * p.t3 - 4 * p.t3)

theorem spu_g03 (p : Prm K) (g : Good p) : InSp (UU p) (su_g03 p) :=
  insp6 (insp_basis (UU p) ⟨5, by decide⟩) (insp_basis (UU p) ⟨2, by decide⟩) (insp_basis (UU p) ⟨1, by decide⟩) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(1)) (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t3 * p.t3 * p.t3 * p.t3) 0 0 0 g.d25
    (fin8_all
      (by show (-(p.t0) + p.t3) * 0 = (1) * 0 + (-(1)) * 0 + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t3 * p.t3 * p.t3 * p.t3) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t0) + p.t3) * 0 = (1) * (2) + (-(1)) * (2) + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t3 * p.t3 * p.t3 * p.t3) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t0) + p.t3) * (1) = (1) * (p.t3 + 2) + (-(1)) * (p.t0 + 2) + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t3 * p.t3 * p.t3 * p.t3) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t0) + p.t3) * (p.t0 + p.t3 + 2) = (1) * (p.t3 * p.t3 + 2 * p.t3) + (-(1)) * (p.t0 * p.t0 + 2 * p.t0) + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t3 * p.t3 * p.t3 * p.t3) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t0) + p.t3) * (-(1)) = (1) * (-(p.t3)) + (-(1)) * (-(p.t0)) + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t3 * p.t3 * p.t3 * p.t3) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t0) + p.t3) * (-(p.t0) - p.t3 - 2) = (1) * (-(p.t3 * p.t3) - 2 * p.t3) + (-(1)) * (-(p.t0 * p.t0) - 2 * p.t0) + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t3 * p.t3 * p.t3 * p.t3) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t0) + p.t3) * (-(p.t0 * p.t0) - p.t0 * p.t3 - 3 * p.t0 - p.t3 * p.t3 - 3 * p.t3 - 2) = (1) * (-(p.t3 * p.t3 * p.t3) - 3 * p.t3 * p.t3 - 2 * p.t3) + (-(1)) * (-(p.t0 * p.t0 * p.t0) - 3 * p.t0 * p.t0 - 2 * p.t0) + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t3 * p.t3 * p.t3 * p.t3) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t0) + p.t3) * (-(4 * p.t0 * p.t0) - 4 * p.t0 * p.t3 - 4 * p.t0 - 4 * p.t3 * p.t3 - 4 * p.t3) = (1) * (-(p.t3 * p.t3 * p.t3 * p.t3) - 4 * p.t3 * p.t3 * p.t3 - 4 * p.t3 * p.t3) + (-(1)) * (-(p.t0 * p.t0 * p.t0 * p.t0) - 4 * p.t0 * p.t0 * p.t0 - 4 * p.t0 * p.t0) + (-(p.t0 * p.t0 * p.t0 * p.t0) + p.t3 * p.t3 * p.t3 * p.t3) * (1) + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_h012 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then (1) else
    if l.val = 4 then 0 else
    if l.val = 5 then (-(1)) else
    if l.val = 6 then (-(p.t0) - p.t1 - p.t2 - 3) else
    (-(4 * p.t0) - 4 * p.t1 - 4 * p.t2 - 4)

theorem spu_h012 (p : Prm K) (g : Good p) : InSp (UU p) (su_h012 p) :=
  insp6 (spu_g02 p g) (spu_g01 p g) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(1)) 0 0 0 0 g.d26
    (fin8_all
      (by show (-(p.t1) + p.t2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t1) + p.t2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t1) + p.t2) * 0 = (1) * (1) + (-(1)) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t1) + p.t2) * (1) = (1) * (p.t0 + p.t2 + 2) + (-(1)) * (p.t0 + p.t1 + 2) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t1) + p.t2) * 0 = (1) * (-(1)) + (-(1)) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t1) + p.t2) * (-(1)) = (1) * (-(p.t0) - p.t2 - 2) + (-(1)) * (-(p.t0) - p.t1 - 2) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t1) + p.t2) * (-(p.t0) - p.t1 - p.t2 - 3) = (1) * (-(p.t0 * p.t0) - p.t0 * p.t2 - 3 * p.t0 - p.t2 * p.t2 - 3 * p.t2 - 2) + (-(1)) * (-(p.t0 * p.t0) - p.t0 * p.t1 - 3 * p.t0 - p.t1 * p.t1 - 3 * p.t1 - 2) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t1) + p.t2) * (-(4 * p.t0) - 4 * p.t1 - 4 * p.t2 - 4) = (1) * (-(4 * p.t0 * p.t0) - 4 * p.t0 * p.t2 - 4 * p.t0 - 4 * p.t2 * p.t2 - 4 * p.t2) + (-(1)) * (-(4 * p.t0 * p.t0) - 4 * p.t0 * p.t1 - 4 * p.t0 - 4 * p.t1 * p.t1 - 4 * p.t1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_h013 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then (1) else
    if l.val = 4 then 0 else
    if l.val = 5 then (-(1)) else
    if l.val = 6 then (-(p.t0) - p.t1 - p.t3 - 3) else
    (-(4 * p.t0) - 4 * p.t1 - 4 * p.t3 - 4)

theorem spu_h013 (p : Prm K) (g : Good p) : InSp (UU p) (su_h013 p) :=
  insp6 (spu_g03 p g) (spu_g01 p g) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(1)) 0 0 0 0 g.d27
    (fin8_all
      (by show (-(p.t1) + p.t3) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t1) + p.t3) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t1) + p.t3) * 0 = (1) * (1) + (-(1)) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t1) + p.t3) * (1) = (1) * (p.t0 + p.t3 + 2) + (-(1)) * (p.t0 + p.t1 + 2) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t1) + p.t3) * 0 = (1) * (-(1)) + (-(1)) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t1) + p.t3) * (-(1)) = (1) * (-(p.t0) - p.t3 - 2) + (-(1)) * (-(p.t0) - p.t1 - 2) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t1) + p.t3) * (-(p.t0) - p.t1 - p.t3 - 3) = (1) * (-(p.t0 * p.t0) - p.t0 * p.t3 - 3 * p.t0 - p.t3 * p.t3 - 3 * p.t3 - 2) + (-(1)) * (-(p.t0 * p.t0) - p.t0 * p.t1 - 3 * p.t0 - p.t1 * p.t1 - 3 * p.t1 - 2) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t1) + p.t3) * (-(4 * p.t0) - 4 * p.t1 - 4 * p.t3 - 4) = (1) * (-(4 * p.t0 * p.t0) - 4 * p.t0 * p.t3 - 4 * p.t0 - 4 * p.t3 * p.t3 - 4 * p.t3) + (-(1)) * (-(4 * p.t0 * p.t0) - 4 * p.t0 * p.t1 - 4 * p.t0 - 4 * p.t1 * p.t1 - 4 * p.t1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_P3 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then (-(1)) else
    (-(4))

theorem spu_P3 (p : Prm K) (g : Good p) : InSp (UU p) (su_P3 p) :=
  insp6 (spu_h013 p g) (spu_h012 p g) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(1)) 0 0 0 0 g.d28
    (fin8_all
      (by show (-(p.t2) + p.t3) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t2) + p.t3) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t2) + p.t3) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t2) + p.t3) * 0 = (1) * (1) + (-(1)) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t2) + p.t3) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t2) + p.t3) * 0 = (1) * (-(1)) + (-(1)) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t2) + p.t3) * (-(1)) = (1) * (-(p.t0) - p.t1 - p.t3 - 3) + (-(1)) * (-(p.t0) - p.t1 - p.t2 - 3) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.t2) + p.t3) * (-(4)) = (1) * (-(4 * p.t0) - 4 * p.t1 - 4 * p.t3 - 4) + (-(1)) * (-(4 * p.t0) - 4 * p.t1 - 4 * p.t2 - 4) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_P2 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then (1) else
    if l.val = 4 then 0 else
    if l.val = 5 then (-(1)) else
    if l.val = 6 then (-(3)) else
    (-(4))

theorem spu_P2 (p : Prm K) (g : Good p) : InSp (UU p) (su_P2 p) :=
  insp6 (spu_h012 p g) (spu_P3 p g) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(p.t0) - p.t1 - p.t2) 0 0 0 0 one_ne'
    (fin8_all
      (by show (1) * 0 = (1) * 0 + (-(p.t0) - p.t1 - p.t2) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.t0) - p.t1 - p.t2) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.t0) - p.t1 - p.t2) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (1) * (1) + (-(p.t0) - p.t1 - p.t2) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.t0) - p.t1 - p.t2) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (-(1)) = (1) * (-(1)) + (-(p.t0) - p.t1 - p.t2) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (-(3)) = (1) * (-(p.t0) - p.t1 - p.t2 - 3) + (-(p.t0) - p.t1 - p.t2) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (-(4)) = (1) * (-(4 * p.t0) - 4 * p.t1 - 4 * p.t2 - 4) + (-(p.t0) - p.t1 - p.t2) * (-(4)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_P1 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then (2) else
    if l.val = 4 then (-(1)) else
    if l.val = 5 then (-(2)) else
    if l.val = 6 then (-(2)) else
    0

theorem spu_P1 (p : Prm K) (g : Good p) : InSp (UU p) (su_P1 p) :=
  insp6 (spu_g01 p g) (spu_P2 p g) (spu_P3 p g) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(p.t0) - p.t1) (-(p.t0 * p.t0) - p.t0 * p.t1 - p.t1 * p.t1) 0 0 0 one_ne'
    (fin8_all
      (by show (1) * 0 = (1) * 0 + (-(p.t0) - p.t1) * 0 + (-(p.t0 * p.t0) - p.t0 * p.t1 - p.t1 * p.t1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.t0) - p.t1) * 0 + (-(p.t0 * p.t0) - p.t0 * p.t1 - p.t1 * p.t1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (1) * (1) + (-(p.t0) - p.t1) * 0 + (-(p.t0 * p.t0) - p.t0 * p.t1 - p.t1 * p.t1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (2) = (1) * (p.t0 + p.t1 + 2) + (-(p.t0) - p.t1) * (1) + (-(p.t0 * p.t0) - p.t0 * p.t1 - p.t1 * p.t1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (-(1)) = (1) * (-(1)) + (-(p.t0) - p.t1) * 0 + (-(p.t0 * p.t0) - p.t0 * p.t1 - p.t1 * p.t1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (-(2)) = (1) * (-(p.t0) - p.t1 - 2) + (-(p.t0) - p.t1) * (-(1)) + (-(p.t0 * p.t0) - p.t0 * p.t1 - p.t1 * p.t1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (-(2)) = (1) * (-(p.t0 * p.t0) - p.t0 * p.t1 - 3 * p.t0 - p.t1 * p.t1 - 3 * p.t1 - 2) + (-(p.t0) - p.t1) * (-(3)) + (-(p.t0 * p.t0) - p.t0 * p.t1 - p.t1 * p.t1) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (-(4 * p.t0 * p.t0) - 4 * p.t0 * p.t1 - 4 * p.t0 - 4 * p.t1 * p.t1 - 4 * p.t1) + (-(p.t0) - p.t1) * (-(4)) + (-(p.t0 * p.t0) - p.t0 * p.t1 - p.t1 * p.t1) * (-(4)) + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_P0 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2) else
    if l.val = 2 then (2) else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

theorem spu_P0 (p : Prm K) (g : Good p) : InSp (UU p) (su_P0 p) :=
  insp6 (insp_basis (UU p) ⟨2, by decide⟩) (insp_basis (UU p) ⟨1, by decide⟩) (spu_P1 p g) (spu_P2 p g) (spu_P3 p g) (insp_zero (UU p))
    (1) (p.t0 * p.t0 * p.t0 * p.t0) (-(p.t0)) (-(p.t0 * p.t0)) (-(p.t0 * p.t0 * p.t0)) 0 one_ne'
    (fin8_all
      (by show (1) * 0 = (1) * 0 + (p.t0 * p.t0 * p.t0 * p.t0) * 0 + (-(p.t0)) * 0 + (-(p.t0 * p.t0)) * 0 + (-(p.t0 * p.t0 * p.t0)) * 0 + 0 * 0
          ring)
      (by show (1) * (2) = (1) * (2) + (p.t0 * p.t0 * p.t0 * p.t0) * 0 + (-(p.t0)) * 0 + (-(p.t0 * p.t0)) * 0 + (-(p.t0 * p.t0 * p.t0)) * 0 + 0 * 0
          ring)
      (by show (1) * (2) = (1) * (p.t0 + 2) + (p.t0 * p.t0 * p.t0 * p.t0) * 0 + (-(p.t0)) * (1) + (-(p.t0 * p.t0)) * 0 + (-(p.t0 * p.t0 * p.t0)) * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (p.t0 * p.t0 + 2 * p.t0) + (p.t0 * p.t0 * p.t0 * p.t0) * 0 + (-(p.t0)) * (2) + (-(p.t0 * p.t0)) * (1) + (-(p.t0 * p.t0 * p.t0)) * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (-(p.t0)) + (p.t0 * p.t0 * p.t0 * p.t0) * 0 + (-(p.t0)) * (-(1)) + (-(p.t0 * p.t0)) * 0 + (-(p.t0 * p.t0 * p.t0)) * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (-(p.t0 * p.t0) - 2 * p.t0) + (p.t0 * p.t0 * p.t0 * p.t0) * 0 + (-(p.t0)) * (-(2)) + (-(p.t0 * p.t0)) * (-(1)) + (-(p.t0 * p.t0 * p.t0)) * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (-(p.t0 * p.t0 * p.t0) - 3 * p.t0 * p.t0 - 2 * p.t0) + (p.t0 * p.t0 * p.t0 * p.t0) * 0 + (-(p.t0)) * (-(2)) + (-(p.t0 * p.t0)) * (-(3)) + (-(p.t0 * p.t0 * p.t0)) * (-(1)) + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (-(p.t0 * p.t0 * p.t0 * p.t0) - 4 * p.t0 * p.t0 * p.t0 - 4 * p.t0 * p.t0) + (p.t0 * p.t0 * p.t0 * p.t0) * (1) + (-(p.t0)) * 0 + (-(p.t0 * p.t0)) * (-(4)) + (-(p.t0 * p.t0 * p.t0)) * (-(4)) + 0 * 0
          ring))

def su_gp (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then (1) else
    if l.val = 4 then 0 else
    if l.val = 5 then (1) else
    if l.val = 6 then (p.r0 + p.r1 - 1) else
    (-(2 * p.r0) - 2 * p.r1)

theorem spu_gp (p : Prm K) (g : Good p) : InSp (UU p) (su_gp p) :=
  insp6 (insp_basis (UU p) ⟨7, by decide⟩) (insp_basis (UU p) ⟨6, by decide⟩) (insp_basis (UU p) ⟨1, by decide⟩) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(1)) (p.r0 * p.r0 * p.r0 - p.r1 * p.r1 * p.r1) 0 0 0 g.d29
    (fin8_all
      (by show (-(p.r0) + p.r1) * 0 = (1) * 0 + (-(1)) * 0 + (p.r0 * p.r0 * p.r0 - p.r1 * p.r1 * p.r1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.r0) + p.r1) * 0 = (1) * 0 + (-(1)) * 0 + (p.r0 * p.r0 * p.r0 - p.r1 * p.r1 * p.r1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.r0) + p.r1) * 0 = (1) * (1) + (-(1)) * (1) + (p.r0 * p.r0 * p.r0 - p.r1 * p.r1 * p.r1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.r0) + p.r1) * (1) = (1) * (p.r1) + (-(1)) * (p.r0) + (p.r0 * p.r0 * p.r0 - p.r1 * p.r1 * p.r1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.r0) + p.r1) * 0 = (1) * (1) + (-(1)) * (1) + (p.r0 * p.r0 * p.r0 - p.r1 * p.r1 * p.r1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.r0) + p.r1) * (1) = (1) * (p.r1) + (-(1)) * (p.r0) + (p.r0 * p.r0 * p.r0 - p.r1 * p.r1 * p.r1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.r0) + p.r1) * (p.r0 + p.r1 - 1) = (1) * (p.r1 * p.r1 - p.r1) + (-(1)) * (p.r0 * p.r0 - p.r0) + (p.r0 * p.r0 * p.r0 - p.r1 * p.r1 * p.r1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.r0) + p.r1) * (-(2 * p.r0) - 2 * p.r1) = (1) * (p.r1 * p.r1 * p.r1 - 2 * p.r1 * p.r1) + (-(1)) * (p.r0 * p.r0 * p.r0 - 2 * p.r0 * p.r0) + (p.r0 * p.r0 * p.r0 - p.r1 * p.r1 * p.r1) * (1) + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_hp (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then 0 else
    if l.val = 4 then (1) else
    if l.val = 5 then 0 else
    if l.val = 6 then (-(p.r0 * p.r1)) else
    (2 * p.r0 * p.r1)

theorem spu_hp (p : Prm K) (g : Good p) : InSp (UU p) (su_hp p) :=
  insp6 (insp_basis (UU p) ⟨6, by decide⟩) (spu_gp p g) (insp_basis (UU p) ⟨1, by decide⟩) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(p.r0)) (-(p.r0 * p.r0 * p.r0)) 0 0 0 one_ne'
    (fin8_all
      (by show (1) * 0 = (1) * 0 + (-(p.r0)) * 0 + (-(p.r0 * p.r0 * p.r0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.r0)) * 0 + (-(p.r0 * p.r0 * p.r0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (1) * (1) + (-(p.r0)) * 0 + (-(p.r0 * p.r0 * p.r0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (p.r0) + (-(p.r0)) * (1) + (-(p.r0 * p.r0 * p.r0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (1) * (1) + (-(p.r0)) * 0 + (-(p.r0 * p.r0 * p.r0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (p.r0) + (-(p.r0)) * (1) + (-(p.r0 * p.r0 * p.r0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (-(p.r0 * p.r1)) = (1) * (p.r0 * p.r0 - p.r0) + (-(p.r0)) * (p.r0 + p.r1 - 1) + (-(p.r0 * p.r0 * p.r0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (2 * p.r0 * p.r1) = (1) * (p.r0 * p.r0 * p.r0 - 2 * p.r0 * p.r0) + (-(p.r0)) * (-(2 * p.r0) - 2 * p.r1) + (-(p.r0 * p.r0 * p.r0)) * (1) + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_e6 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then (1) else
    0

theorem spu_e6 (p : Prm K) (g : Good p) : InSp (UU p) (su_e6 p) :=
  insp6 (spu_P3 p g) (insp_basis (UU p) ⟨1, by decide⟩) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (-(1)) (-(4)) 0 0 0 0 one_ne'
    (fin8_all
      (by show (1) * 0 = (-(1)) * 0 + (-(4)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (-(1)) * 0 + (-(4)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (-(1)) * 0 + (-(4)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (-(1)) * 0 + (-(4)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (-(1)) * 0 + (-(4)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (-(1)) * 0 + (-(4)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (-(1)) * (-(1)) + (-(4)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (-(1)) * (-(4)) + (-(4)) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_D1 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then (1) else
    if l.val = 4 then 0 else
    if l.val = 5 then (-(1)) else
    if l.val = 6 then (-(1)) else
    0

theorem spu_D1 (p : Prm K) (g : Good p) : InSp (UU p) (su_D1 p) :=
  insp6 (spu_P2 p g) (spu_e6 p g) (insp_basis (UU p) ⟨1, by decide⟩) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (2) (4) 0 0 0 one_ne'
    (fin8_all
      (by show (1) * 0 = (1) * 0 + (2) * 0 + (4) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (2) * 0 + (4) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (2) * 0 + (4) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (1) * (1) + (2) * 0 + (4) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (2) * 0 + (4) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (-(1)) = (1) * (-(1)) + (2) * 0 + (4) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (-(1)) = (1) * (-(3)) + (2) * (1) + (4) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (-(4)) + (2) * 0 + (4) * (1) + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_D0 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then 0 else
    if l.val = 4 then (-(1)) else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

theorem spu_D0 (p : Prm K) (g : Good p) : InSp (UU p) (su_D0 p) :=
  insp6 (spu_P1 p g) (spu_D1 p g) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(2)) 0 0 0 0 one_ne'
    (fin8_all
      (by show (1) * 0 = (1) * 0 + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (1) * (1) + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (2) + (-(2)) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (-(1)) = (1) * (-(1)) + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (-(2)) + (-(2)) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (-(2)) + (-(2)) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_B (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (1) else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then (1) else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

theorem spu_B (p : Prm K) (g : Good p) : InSp (UU p) (su_B p) :=
  insp6 (spu_P0 p g) (spu_D0 p g) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(2)) 0 0 0 0 g.h2
    (fin8_all
      (by show (2) * 0 = (1) * 0 + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * (1) = (1) * (2) + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * (2) + (-(2)) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * (1) = (1) * 0 + (-(2)) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_Ep1 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then (1) else
    if l.val = 4 then 0 else
    if l.val = 5 then (1) else
    if l.val = 6 then (-(1)) else
    0

theorem spu_Ep1 (p : Prm K) (g : Good p) : InSp (UU p) (su_Ep1 p) :=
  insp6 (spu_gp p g) (spu_e6 p g) (insp_basis (UU p) ⟨1, by decide⟩) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(p.r0) - p.r1) (2 * p.r0 + 2 * p.r1) 0 0 0 one_ne'
    (fin8_all
      (by show (1) * 0 = (1) * 0 + (-(p.r0) - p.r1) * 0 + (2 * p.r0 + 2 * p.r1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.r0) - p.r1) * 0 + (2 * p.r0 + 2 * p.r1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.r0) - p.r1) * 0 + (2 * p.r0 + 2 * p.r1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (1) * (1) + (-(p.r0) - p.r1) * 0 + (2 * p.r0 + 2 * p.r1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.r0) - p.r1) * 0 + (2 * p.r0 + 2 * p.r1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (1) * (1) + (-(p.r0) - p.r1) * 0 + (2 * p.r0 + 2 * p.r1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (-(1)) = (1) * (p.r0 + p.r1 - 1) + (-(p.r0) - p.r1) * (1) + (2 * p.r0 + 2 * p.r1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (-(2 * p.r0) - 2 * p.r1) + (-(p.r0) - p.r1) * 0 + (2 * p.r0 + 2 * p.r1) * (1) + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_Ep0 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then 0 else
    if l.val = 4 then (1) else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

theorem spu_Ep0 (p : Prm K) (g : Good p) : InSp (UU p) (su_Ep0 p) :=
  insp6 (spu_hp p g) (spu_e6 p g) (insp_basis (UU p) ⟨1, by decide⟩) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (p.r0 * p.r1) (-(2 * p.r0 * p.r1)) 0 0 0 one_ne'
    (fin8_all
      (by show (1) * 0 = (1) * 0 + (p.r0 * p.r1) * 0 + (-(2 * p.r0 * p.r1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (p.r0 * p.r1) * 0 + (-(2 * p.r0 * p.r1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (1) * (1) + (p.r0 * p.r1) * 0 + (-(2 * p.r0 * p.r1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (p.r0 * p.r1) * 0 + (-(2 * p.r0 * p.r1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (1) * (1) + (p.r0 * p.r1) * 0 + (-(2 * p.r0 * p.r1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (p.r0 * p.r1) * 0 + (-(2 * p.r0 * p.r1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (-(p.r0 * p.r1)) + (p.r0 * p.r1) * (1) + (-(2 * p.r0 * p.r1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (2 * p.r0 * p.r1) + (p.r0 * p.r1) * 0 + (-(2 * p.r0 * p.r1)) * (1) + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_e3 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then (1) else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

theorem spu_e3 (p : Prm K) (g : Good p) : InSp (UU p) (su_e3 p) :=
  insp6 (spu_Ep1 p g) (spu_D1 p g) (spu_e6 p g) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (1) (2) 0 0 0 g.h2
    (fin8_all
      (by show (2) * 0 = (1) * 0 + (1) * 0 + (2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (1) * 0 + (2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (1) * 0 + (2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * (1) = (1) * (1) + (1) * (1) + (2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (1) * 0 + (2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * (1) + (1) * (-(1)) + (2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * (-(1)) + (1) * (-(1)) + (2) * (1) + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (1) * 0 + (2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_e5 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then (1) else
    if l.val = 6 then 0 else
    0

theorem spu_e5 (p : Prm K) (g : Good p) : InSp (UU p) (su_e5 p) :=
  insp6 (spu_Ep1 p g) (spu_D1 p g) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(1)) 0 0 0 0 g.h2
    (fin8_all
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
      (by show (2) * 0 = (1) * (-(1)) + (-(1)) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_e2 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

theorem spu_e2 (p : Prm K) (g : Good p) : InSp (UU p) (su_e2 p) :=
  insp6 (spu_Ep0 p g) (spu_D0 p g) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (1) 0 0 0 0 g.h2
    (fin8_all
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
          ring)
      (by show (2) * 0 = (1) * 0 + (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_e4 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then (1) else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

theorem spu_e4 (p : Prm K) (g : Good p) : InSp (UU p) (su_e4 p) :=
  insp6 (spu_Ep0 p g) (spu_D0 p g) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(1)) 0 0 0 0 g.h2
    (fin8_all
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
          ring)
      (by show (2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def su_e1 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (1) else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

theorem spu_e1 (p : Prm K) (g : Good p) : InSp (UU p) (su_e1 p) :=
  insp6 (spu_B p g) (spu_e4 p g) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p)) (insp_zero (UU p))
    (1) (-(1)) 0 0 0 0 one_ne'
    (fin8_all
      (by show (1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (1) * (1) + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (1) + (-(1)) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

theorem spanU (p : Prm K) (g : Good p) : ∀ kk, InSp (UU p) (ev kk) :=
  fin8_all
    (insp_congr (z' := UU p ⟨0, by decide⟩) (fin8_all rfl rfl rfl rfl rfl rfl rfl rfl) (insp_basis (UU p) ⟨0, by decide⟩))
    (insp_congr (z' := su_e1 p) (fin8_all rfl rfl rfl rfl rfl rfl rfl rfl) (spu_e1 p g))
    (insp_congr (z' := su_e2 p) (fin8_all rfl rfl rfl rfl rfl rfl rfl rfl) (spu_e2 p g))
    (insp_congr (z' := su_e3 p) (fin8_all rfl rfl rfl rfl rfl rfl rfl rfl) (spu_e3 p g))
    (insp_congr (z' := su_e4 p) (fin8_all rfl rfl rfl rfl rfl rfl rfl rfl) (spu_e4 p g))
    (insp_congr (z' := su_e5 p) (fin8_all rfl rfl rfl rfl rfl rfl rfl rfl) (spu_e5 p g))
    (insp_congr (z' := su_e6 p) (fin8_all rfl rfl rfl rfl rfl rfl rfl rfl) (spu_e6 p g))
    (insp_congr (z' := UU p ⟨1, by decide⟩) (fin8_all rfl rfl rfl rfl rfl rfl rfl rfl) (insp_basis (UU p) ⟨1, by decide⟩))

def sv_g01 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then (1) else
    if l.val = 4 then 0 else
    if l.val = 5 then (-(1)) else
    if l.val = 6 then (-(p.s0) - p.s1 - 1) else
    (-(2 * p.s0) - 2 * p.s1)

theorem spv_g01 (p : Prm K) (g : Good p) : InSp (VV p) (sv_g01 p) :=
  insp6 (insp_basis (VV p) ⟨6, by decide⟩) (insp_basis (VV p) ⟨5, by decide⟩) (insp_basis (VV p) ⟨1, by decide⟩) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(1)) (-(p.s0 * p.s0 * p.s0) + p.s1 * p.s1 * p.s1) 0 0 0 g.d30
    (fin8_all
      (by show (-(p.s0) + p.s1) * 0 = (1) * 0 + (-(1)) * 0 + (-(p.s0 * p.s0 * p.s0) + p.s1 * p.s1 * p.s1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.s0) + p.s1) * 0 = (1) * 0 + (-(1)) * 0 + (-(p.s0 * p.s0 * p.s0) + p.s1 * p.s1 * p.s1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.s0) + p.s1) * 0 = (1) * (1) + (-(1)) * (1) + (-(p.s0 * p.s0 * p.s0) + p.s1 * p.s1 * p.s1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.s0) + p.s1) * (1) = (1) * (p.s1) + (-(1)) * (p.s0) + (-(p.s0 * p.s0 * p.s0) + p.s1 * p.s1 * p.s1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.s0) + p.s1) * 0 = (1) * (-(1)) + (-(1)) * (-(1)) + (-(p.s0 * p.s0 * p.s0) + p.s1 * p.s1 * p.s1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.s0) + p.s1) * (-(1)) = (1) * (-(p.s1)) + (-(1)) * (-(p.s0)) + (-(p.s0 * p.s0 * p.s0) + p.s1 * p.s1 * p.s1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.s0) + p.s1) * (-(p.s0) - p.s1 - 1) = (1) * (-(p.s1 * p.s1) - p.s1) + (-(1)) * (-(p.s0 * p.s0) - p.s0) + (-(p.s0 * p.s0 * p.s0) + p.s1 * p.s1 * p.s1) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.s0) + p.s1) * (-(2 * p.s0) - 2 * p.s1) = (1) * (-(p.s1 * p.s1 * p.s1) - 2 * p.s1 * p.s1) + (-(1)) * (-(p.s0 * p.s0 * p.s0) - 2 * p.s0 * p.s0) + (-(p.s0 * p.s0 * p.s0) + p.s1 * p.s1 * p.s1) * (1) + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_g02 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then (1) else
    if l.val = 4 then 0 else
    if l.val = 5 then (-(1)) else
    if l.val = 6 then (-(p.s0) - p.s2 - 1) else
    (-(2 * p.s0) - 2 * p.s2)

theorem spv_g02 (p : Prm K) (g : Good p) : InSp (VV p) (sv_g02 p) :=
  insp6 (insp_basis (VV p) ⟨7, by decide⟩) (insp_basis (VV p) ⟨5, by decide⟩) (insp_basis (VV p) ⟨1, by decide⟩) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(1)) (-(p.s0 * p.s0 * p.s0) + p.s2 * p.s2 * p.s2) 0 0 0 g.d31
    (fin8_all
      (by show (-(p.s0) + p.s2) * 0 = (1) * 0 + (-(1)) * 0 + (-(p.s0 * p.s0 * p.s0) + p.s2 * p.s2 * p.s2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.s0) + p.s2) * 0 = (1) * 0 + (-(1)) * 0 + (-(p.s0 * p.s0 * p.s0) + p.s2 * p.s2 * p.s2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.s0) + p.s2) * 0 = (1) * (1) + (-(1)) * (1) + (-(p.s0 * p.s0 * p.s0) + p.s2 * p.s2 * p.s2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.s0) + p.s2) * (1) = (1) * (p.s2) + (-(1)) * (p.s0) + (-(p.s0 * p.s0 * p.s0) + p.s2 * p.s2 * p.s2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.s0) + p.s2) * 0 = (1) * (-(1)) + (-(1)) * (-(1)) + (-(p.s0 * p.s0 * p.s0) + p.s2 * p.s2 * p.s2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.s0) + p.s2) * (-(1)) = (1) * (-(p.s2)) + (-(1)) * (-(p.s0)) + (-(p.s0 * p.s0 * p.s0) + p.s2 * p.s2 * p.s2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.s0) + p.s2) * (-(p.s0) - p.s2 - 1) = (1) * (-(p.s2 * p.s2) - p.s2) + (-(1)) * (-(p.s0 * p.s0) - p.s0) + (-(p.s0 * p.s0 * p.s0) + p.s2 * p.s2 * p.s2) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.s0) + p.s2) * (-(2 * p.s0) - 2 * p.s2) = (1) * (-(p.s2 * p.s2 * p.s2) - 2 * p.s2 * p.s2) + (-(1)) * (-(p.s0 * p.s0 * p.s0) - 2 * p.s0 * p.s0) + (-(p.s0 * p.s0 * p.s0) + p.s2 * p.s2 * p.s2) * (1) + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_D2 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then (-(1)) else
    (-(2))

theorem spv_D2 (p : Prm K) (g : Good p) : InSp (VV p) (sv_D2 p) :=
  insp6 (spv_g02 p g) (spv_g01 p g) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(1)) 0 0 0 0 g.d32
    (fin8_all
      (by show (-(p.s1) + p.s2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.s1) + p.s2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.s1) + p.s2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.s1) + p.s2) * 0 = (1) * (1) + (-(1)) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.s1) + p.s2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.s1) + p.s2) * 0 = (1) * (-(1)) + (-(1)) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.s1) + p.s2) * (-(1)) = (1) * (-(p.s0) - p.s2 - 1) + (-(1)) * (-(p.s0) - p.s1 - 1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.s1) + p.s2) * (-(2)) = (1) * (-(2 * p.s0) - 2 * p.s2) + (-(1)) * (-(2 * p.s0) - 2 * p.s1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_D1 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then (1) else
    if l.val = 4 then 0 else
    if l.val = 5 then (-(1)) else
    if l.val = 6 then (-(1)) else
    0

theorem spv_D1 (p : Prm K) (g : Good p) : InSp (VV p) (sv_D1 p) :=
  insp6 (spv_g01 p g) (spv_D2 p g) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(p.s0) - p.s1) 0 0 0 0 one_ne'
    (fin8_all
      (by show (1) * 0 = (1) * 0 + (-(p.s0) - p.s1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.s0) - p.s1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.s0) - p.s1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (1) * (1) + (-(p.s0) - p.s1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.s0) - p.s1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (-(1)) = (1) * (-(1)) + (-(p.s0) - p.s1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (-(1)) = (1) * (-(p.s0) - p.s1 - 1) + (-(p.s0) - p.s1) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (-(2 * p.s0) - 2 * p.s1) + (-(p.s0) - p.s1) * (-(2)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_D0 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then 0 else
    if l.val = 4 then (-(1)) else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

theorem spv_D0 (p : Prm K) (g : Good p) : InSp (VV p) (sv_D0 p) :=
  insp6 (insp_basis (VV p) ⟨5, by decide⟩) (insp_basis (VV p) ⟨1, by decide⟩) (spv_D1 p g) (spv_D2 p g) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (p.s0 * p.s0 * p.s0) (-(p.s0)) (-(p.s0 * p.s0)) 0 0 one_ne'
    (fin8_all
      (by show (1) * 0 = (1) * 0 + (p.s0 * p.s0 * p.s0) * 0 + (-(p.s0)) * 0 + (-(p.s0 * p.s0)) * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (p.s0 * p.s0 * p.s0) * 0 + (-(p.s0)) * 0 + (-(p.s0 * p.s0)) * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (1) * (1) + (p.s0 * p.s0 * p.s0) * 0 + (-(p.s0)) * 0 + (-(p.s0 * p.s0)) * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (p.s0) + (p.s0 * p.s0 * p.s0) * 0 + (-(p.s0)) * (1) + (-(p.s0 * p.s0)) * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (-(1)) = (1) * (-(1)) + (p.s0 * p.s0 * p.s0) * 0 + (-(p.s0)) * 0 + (-(p.s0 * p.s0)) * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (-(p.s0)) + (p.s0 * p.s0 * p.s0) * 0 + (-(p.s0)) * (-(1)) + (-(p.s0 * p.s0)) * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (-(p.s0 * p.s0) - p.s0) + (p.s0 * p.s0 * p.s0) * 0 + (-(p.s0)) * (-(1)) + (-(p.s0 * p.s0)) * (-(1)) + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (-(p.s0 * p.s0 * p.s0) - 2 * p.s0 * p.s0) + (p.s0 * p.s0 * p.s0) * (1) + (-(p.s0)) * 0 + (-(p.s0 * p.s0)) * (-(2)) + 0 * 0 + 0 * 0
          ring))

def sv_h0 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2) else
    if l.val = 2 then (2 * p.m0 + 2) else
    if l.val = 3 then (2 * p.m0 * p.m0 + 4 * p.m0) else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

theorem spv_h0 (p : Prm K) (g : Good p) : InSp (VV p) (sv_h0 p) :=
  insp6 (insp_basis (VV p) ⟨2, by decide⟩) (insp_basis (VV p) ⟨0, by decide⟩) (spv_D0 p g) (spv_D1 p g) (spv_D2 p g) (insp_basis (VV p) ⟨1, by decide⟩)
    (1) (-(2)) (p.m0 * p.m0 + 2 * p.m0) (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) (p.m0 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0 * p.m0) (-(p.m0 * p.m0 * p.m0 * p.m0 * p.m0) - 2 * p.m0 * p.m0 * p.m0 * p.m0) g.d0
    (fin8_all
      (by show (p.m0) * 0 = (1) * (2) + (-(2)) * (1) + (p.m0 * p.m0 + 2 * p.m0) * 0 + (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) * 0 + (p.m0 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0 * p.m0) * 0 + (-(p.m0 * p.m0 * p.m0 * p.m0 * p.m0) - 2 * p.m0 * p.m0 * p.m0 * p.m0) * 0
          ring)
      (by show (p.m0) * (2) = (1) * (2 * p.m0) + (-(2)) * 0 + (p.m0 * p.m0 + 2 * p.m0) * 0 + (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) * 0 + (p.m0 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0 * p.m0) * 0 + (-(p.m0 * p.m0 * p.m0 * p.m0 * p.m0) - 2 * p.m0 * p.m0 * p.m0 * p.m0) * 0
          ring)
      (by show (p.m0) * (2 * p.m0 + 2) = (1) * (p.m0 * p.m0) + (-(2)) * 0 + (p.m0 * p.m0 + 2 * p.m0) * (1) + (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) * 0 + (p.m0 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0 * p.m0) * 0 + (-(p.m0 * p.m0 * p.m0 * p.m0 * p.m0) - 2 * p.m0 * p.m0 * p.m0 * p.m0) * 0
          ring)
      (by show (p.m0) * (2 * p.m0 * p.m0 + 4 * p.m0) = (1) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (-(2)) * 0 + (p.m0 * p.m0 + 2 * p.m0) * 0 + (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) * (1) + (p.m0 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0 * p.m0) * 0 + (-(p.m0 * p.m0 * p.m0 * p.m0 * p.m0) - 2 * p.m0 * p.m0 * p.m0 * p.m0) * 0
          ring)
      (by show (p.m0) * 0 = (1) * (p.m0 * p.m0 + 2 * p.m0) + (-(2)) * 0 + (p.m0 * p.m0 + 2 * p.m0) * (-(1)) + (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) * 0 + (p.m0 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0 * p.m0) * 0 + (-(p.m0 * p.m0 * p.m0 * p.m0 * p.m0) - 2 * p.m0 * p.m0 * p.m0 * p.m0) * 0
          ring)
      (by show (p.m0) * 0 = (1) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (-(2)) * 0 + (p.m0 * p.m0 + 2 * p.m0) * 0 + (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) * (-(1)) + (p.m0 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0 * p.m0) * 0 + (-(p.m0 * p.m0 * p.m0 * p.m0 * p.m0) - 2 * p.m0 * p.m0 * p.m0 * p.m0) * 0
          ring)
      (by show (p.m0) * 0 = (1) * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (-(2)) * 0 + (p.m0 * p.m0 + 2 * p.m0) * 0 + (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) * (-(1)) + (p.m0 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0 * p.m0) * (-(1)) + (-(p.m0 * p.m0 * p.m0 * p.m0 * p.m0) - 2 * p.m0 * p.m0 * p.m0 * p.m0) * 0
          ring)
      (by show (p.m0) * 0 = (1) * (p.m0 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0) + (-(2)) * 0 + (p.m0 * p.m0 + 2 * p.m0) * 0 + (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) * 0 + (p.m0 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0 * p.m0) * (-(2)) + (-(p.m0 * p.m0 * p.m0 * p.m0 * p.m0) - 2 * p.m0 * p.m0 * p.m0 * p.m0) * (1)
          ring))

def sv_h1 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2) else
    if l.val = 2 then (2 * p.m1 + 2) else
    if l.val = 3 then (2 * p.m1 * p.m1 + 4 * p.m1) else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

theorem spv_h1 (p : Prm K) (g : Good p) : InSp (VV p) (sv_h1 p) :=
  insp6 (insp_basis (VV p) ⟨3, by decide⟩) (insp_basis (VV p) ⟨0, by decide⟩) (spv_D0 p g) (spv_D1 p g) (spv_D2 p g) (insp_basis (VV p) ⟨1, by decide⟩)
    (1) (-(2)) (p.m1 * p.m1 + 2 * p.m1) (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) (p.m1 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1 * p.m1) (-(p.m1 * p.m1 * p.m1 * p.m1 * p.m1) - 2 * p.m1 * p.m1 * p.m1 * p.m1) g.d1
    (fin8_all
      (by show (p.m1) * 0 = (1) * (2) + (-(2)) * (1) + (p.m1 * p.m1 + 2 * p.m1) * 0 + (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) * 0 + (p.m1 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1 * p.m1) * 0 + (-(p.m1 * p.m1 * p.m1 * p.m1 * p.m1) - 2 * p.m1 * p.m1 * p.m1 * p.m1) * 0
          ring)
      (by show (p.m1) * (2) = (1) * (2 * p.m1) + (-(2)) * 0 + (p.m1 * p.m1 + 2 * p.m1) * 0 + (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) * 0 + (p.m1 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1 * p.m1) * 0 + (-(p.m1 * p.m1 * p.m1 * p.m1 * p.m1) - 2 * p.m1 * p.m1 * p.m1 * p.m1) * 0
          ring)
      (by show (p.m1) * (2 * p.m1 + 2) = (1) * (p.m1 * p.m1) + (-(2)) * 0 + (p.m1 * p.m1 + 2 * p.m1) * (1) + (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) * 0 + (p.m1 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1 * p.m1) * 0 + (-(p.m1 * p.m1 * p.m1 * p.m1 * p.m1) - 2 * p.m1 * p.m1 * p.m1 * p.m1) * 0
          ring)
      (by show (p.m1) * (2 * p.m1 * p.m1 + 4 * p.m1) = (1) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (-(2)) * 0 + (p.m1 * p.m1 + 2 * p.m1) * 0 + (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) * (1) + (p.m1 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1 * p.m1) * 0 + (-(p.m1 * p.m1 * p.m1 * p.m1 * p.m1) - 2 * p.m1 * p.m1 * p.m1 * p.m1) * 0
          ring)
      (by show (p.m1) * 0 = (1) * (p.m1 * p.m1 + 2 * p.m1) + (-(2)) * 0 + (p.m1 * p.m1 + 2 * p.m1) * (-(1)) + (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) * 0 + (p.m1 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1 * p.m1) * 0 + (-(p.m1 * p.m1 * p.m1 * p.m1 * p.m1) - 2 * p.m1 * p.m1 * p.m1 * p.m1) * 0
          ring)
      (by show (p.m1) * 0 = (1) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (-(2)) * 0 + (p.m1 * p.m1 + 2 * p.m1) * 0 + (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) * (-(1)) + (p.m1 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1 * p.m1) * 0 + (-(p.m1 * p.m1 * p.m1 * p.m1 * p.m1) - 2 * p.m1 * p.m1 * p.m1 * p.m1) * 0
          ring)
      (by show (p.m1) * 0 = (1) * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (-(2)) * 0 + (p.m1 * p.m1 + 2 * p.m1) * 0 + (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) * (-(1)) + (p.m1 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1 * p.m1) * (-(1)) + (-(p.m1 * p.m1 * p.m1 * p.m1 * p.m1) - 2 * p.m1 * p.m1 * p.m1 * p.m1) * 0
          ring)
      (by show (p.m1) * 0 = (1) * (p.m1 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1) + (-(2)) * 0 + (p.m1 * p.m1 + 2 * p.m1) * 0 + (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) * 0 + (p.m1 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1 * p.m1) * (-(2)) + (-(p.m1 * p.m1 * p.m1 * p.m1 * p.m1) - 2 * p.m1 * p.m1 * p.m1 * p.m1) * (1)
          ring))

def sv_h2 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2) else
    if l.val = 2 then (2 * p.m2 + 2) else
    if l.val = 3 then (2 * p.m2 * p.m2 + 4 * p.m2) else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

theorem spv_h2 (p : Prm K) (g : Good p) : InSp (VV p) (sv_h2 p) :=
  insp6 (insp_basis (VV p) ⟨4, by decide⟩) (insp_basis (VV p) ⟨0, by decide⟩) (spv_D0 p g) (spv_D1 p g) (spv_D2 p g) (insp_basis (VV p) ⟨1, by decide⟩)
    (1) (-(2)) (p.m2 * p.m2 + 2 * p.m2) (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) (p.m2 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2 * p.m2) (-(p.m2 * p.m2 * p.m2 * p.m2 * p.m2) - 2 * p.m2 * p.m2 * p.m2 * p.m2) g.d2
    (fin8_all
      (by show (p.m2) * 0 = (1) * (2) + (-(2)) * (1) + (p.m2 * p.m2 + 2 * p.m2) * 0 + (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) * 0 + (p.m2 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2 * p.m2) * 0 + (-(p.m2 * p.m2 * p.m2 * p.m2 * p.m2) - 2 * p.m2 * p.m2 * p.m2 * p.m2) * 0
          ring)
      (by show (p.m2) * (2) = (1) * (2 * p.m2) + (-(2)) * 0 + (p.m2 * p.m2 + 2 * p.m2) * 0 + (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) * 0 + (p.m2 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2 * p.m2) * 0 + (-(p.m2 * p.m2 * p.m2 * p.m2 * p.m2) - 2 * p.m2 * p.m2 * p.m2 * p.m2) * 0
          ring)
      (by show (p.m2) * (2 * p.m2 + 2) = (1) * (p.m2 * p.m2) + (-(2)) * 0 + (p.m2 * p.m2 + 2 * p.m2) * (1) + (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) * 0 + (p.m2 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2 * p.m2) * 0 + (-(p.m2 * p.m2 * p.m2 * p.m2 * p.m2) - 2 * p.m2 * p.m2 * p.m2 * p.m2) * 0
          ring)
      (by show (p.m2) * (2 * p.m2 * p.m2 + 4 * p.m2) = (1) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (-(2)) * 0 + (p.m2 * p.m2 + 2 * p.m2) * 0 + (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) * (1) + (p.m2 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2 * p.m2) * 0 + (-(p.m2 * p.m2 * p.m2 * p.m2 * p.m2) - 2 * p.m2 * p.m2 * p.m2 * p.m2) * 0
          ring)
      (by show (p.m2) * 0 = (1) * (p.m2 * p.m2 + 2 * p.m2) + (-(2)) * 0 + (p.m2 * p.m2 + 2 * p.m2) * (-(1)) + (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) * 0 + (p.m2 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2 * p.m2) * 0 + (-(p.m2 * p.m2 * p.m2 * p.m2 * p.m2) - 2 * p.m2 * p.m2 * p.m2 * p.m2) * 0
          ring)
      (by show (p.m2) * 0 = (1) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (-(2)) * 0 + (p.m2 * p.m2 + 2 * p.m2) * 0 + (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) * (-(1)) + (p.m2 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2 * p.m2) * 0 + (-(p.m2 * p.m2 * p.m2 * p.m2 * p.m2) - 2 * p.m2 * p.m2 * p.m2 * p.m2) * 0
          ring)
      (by show (p.m2) * 0 = (1) * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (-(2)) * 0 + (p.m2 * p.m2 + 2 * p.m2) * 0 + (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) * (-(1)) + (p.m2 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2 * p.m2) * (-(1)) + (-(p.m2 * p.m2 * p.m2 * p.m2 * p.m2) - 2 * p.m2 * p.m2 * p.m2 * p.m2) * 0
          ring)
      (by show (p.m2) * 0 = (1) * (p.m2 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2) + (-(2)) * 0 + (p.m2 * p.m2 + 2 * p.m2) * 0 + (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) * 0 + (p.m2 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2 * p.m2) * (-(2)) + (-(p.m2 * p.m2 * p.m2 * p.m2 * p.m2) - 2 * p.m2 * p.m2 * p.m2 * p.m2) * (1)
          ring))

def sv_gq01 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (2) else
    if l.val = 3 then (2 * p.m0 + 2 * p.m1 + 4) else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

theorem spv_gq01 (p : Prm K) (g : Good p) : InSp (VV p) (sv_gq01 p) :=
  insp6 (spv_h1 p g) (spv_h0 p g) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(1)) 0 0 0 0 g.d33
    (fin8_all
      (by show (-(p.m0) + p.m1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m1) * 0 = (1) * (2) + (-(1)) * (2) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m1) * (2) = (1) * (2 * p.m1 + 2) + (-(1)) * (2 * p.m0 + 2) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m1) * (2 * p.m0 + 2 * p.m1 + 4) = (1) * (2 * p.m1 * p.m1 + 4 * p.m1) + (-(1)) * (2 * p.m0 * p.m0 + 4 * p.m0) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_gq02 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (2) else
    if l.val = 3 then (2 * p.m0 + 2 * p.m2 + 4) else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

theorem spv_gq02 (p : Prm K) (g : Good p) : InSp (VV p) (sv_gq02 p) :=
  insp6 (spv_h2 p g) (spv_h0 p g) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(1)) 0 0 0 0 g.d34
    (fin8_all
      (by show (-(p.m0) + p.m2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m2) * 0 = (1) * (2) + (-(1)) * (2) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m2) * (2) = (1) * (2 * p.m2 + 2) + (-(1)) * (2 * p.m0 + 2) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m2) * (2 * p.m0 + 2 * p.m2 + 4) = (1) * (2 * p.m2 * p.m2 + 4 * p.m2) + (-(1)) * (2 * p.m0 * p.m0 + 4 * p.m0) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m0) + p.m2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_Q2 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then (2) else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

theorem spv_Q2 (p : Prm K) (g : Good p) : InSp (VV p) (sv_Q2 p) :=
  insp6 (spv_gq02 p g) (spv_gq01 p g) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(1)) 0 0 0 0 g.d35
    (fin8_all
      (by show (-(p.m1) + p.m2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m1) + p.m2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m1) + p.m2) * 0 = (1) * (2) + (-(1)) * (2) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m1) + p.m2) * (2) = (1) * (2 * p.m0 + 2 * p.m2 + 4) + (-(1)) * (2 * p.m0 + 2 * p.m1 + 4) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m1) + p.m2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m1) + p.m2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m1) + p.m2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (-(p.m1) + p.m2) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_Q1 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (2) else
    if l.val = 3 then (4) else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

theorem spv_Q1 (p : Prm K) (g : Good p) : InSp (VV p) (sv_Q1 p) :=
  insp6 (spv_gq01 p g) (spv_Q2 p g) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(p.m0) - p.m1) 0 0 0 0 one_ne'
    (fin8_all
      (by show (1) * 0 = (1) * 0 + (-(p.m0) - p.m1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.m0) - p.m1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (2) = (1) * (2) + (-(p.m0) - p.m1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (4) = (1) * (2 * p.m0 + 2 * p.m1 + 4) + (-(p.m0) - p.m1) * (2) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.m0) - p.m1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.m0) - p.m1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.m0) - p.m1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.m0) - p.m1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_Q0 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (2) else
    if l.val = 2 then (2) else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

theorem spv_Q0 (p : Prm K) (g : Good p) : InSp (VV p) (sv_Q0 p) :=
  insp6 (spv_h0 p g) (spv_Q1 p g) (spv_Q2 p g) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(p.m0)) (-(p.m0 * p.m0)) 0 0 0 one_ne'
    (fin8_all
      (by show (1) * 0 = (1) * 0 + (-(p.m0)) * 0 + (-(p.m0 * p.m0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (2) = (1) * (2) + (-(p.m0)) * 0 + (-(p.m0 * p.m0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (2) = (1) * (2 * p.m0 + 2) + (-(p.m0)) * (2) + (-(p.m0 * p.m0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (2 * p.m0 * p.m0 + 4 * p.m0) + (-(p.m0)) * (4) + (-(p.m0 * p.m0)) * (2) + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.m0)) * 0 + (-(p.m0 * p.m0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.m0)) * 0 + (-(p.m0 * p.m0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.m0)) * 0 + (-(p.m0 * p.m0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(p.m0)) * 0 + (-(p.m0 * p.m0)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_e3 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then (1) else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

theorem spv_e3 (p : Prm K) (g : Good p) : InSp (VV p) (sv_e3 p) :=
  insp6 (spv_Q2 p g) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) 0 0 0 0 0 g.h2
    (fin8_all
      (by show (2) * 0 = (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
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
          ring))

def sv_e2 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then (1) else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

theorem spv_e2 (p : Prm K) (g : Good p) : InSp (VV p) (sv_e2 p) :=
  insp6 (spv_Q1 p g) (spv_e3 p g) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(4)) 0 0 0 0 g.h2
    (fin8_all
      (by show (2) * 0 = (1) * 0 + (-(4)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(4)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * (1) = (1) * (2) + (-(4)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * (4) + (-(4)) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(4)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(4)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(4)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(4)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_e1 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then (1) else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

theorem spv_e1 (p : Prm K) (g : Good p) : InSp (VV p) (sv_e1 p) :=
  insp6 (spv_Q0 p g) (spv_e2 p g) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(2)) 0 0 0 0 g.h2
    (fin8_all
      (by show (2) * 0 = (1) * 0 + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * (1) = (1) * (2) + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * (2) + (-(2)) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (2) * 0 = (1) * 0 + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_e6 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then 0 else
    if l.val = 6 then (1) else
    0

theorem spv_e6 (p : Prm K) (g : Good p) : InSp (VV p) (sv_e6 p) :=
  insp6 (spv_D2 p g) (insp_basis (VV p) ⟨1, by decide⟩) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (-(1)) (-(2)) 0 0 0 0 one_ne'
    (fin8_all
      (by show (1) * 0 = (-(1)) * 0 + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (-(1)) * 0 + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (-(1)) * 0 + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (-(1)) * 0 + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (-(1)) * 0 + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (-(1)) * 0 + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (-(1)) * (-(1)) + (-(2)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (-(1)) * (-(2)) + (-(2)) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_e4 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then (1) else
    if l.val = 5 then 0 else
    if l.val = 6 then 0 else
    0

theorem spv_e4 (p : Prm K) (g : Good p) : InSp (VV p) (sv_e4 p) :=
  insp6 (spv_e2 p g) (spv_D0 p g) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(1)) 0 0 0 0 one_ne'
    (fin8_all
      (by show (1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (1) + (-(1)) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (1) * 0 + (-(1)) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

def sv_e5 (p : Prm K) : Fin 8 → K := fun l =>
    if l.val = 0 then 0 else
    if l.val = 1 then 0 else
    if l.val = 2 then 0 else
    if l.val = 3 then 0 else
    if l.val = 4 then 0 else
    if l.val = 5 then (1) else
    if l.val = 6 then 0 else
    0

theorem spv_e5 (p : Prm K) (g : Good p) : InSp (VV p) (sv_e5 p) :=
  insp6 (spv_e3 p g) (spv_e6 p g) (spv_D1 p g) (insp_zero (VV p)) (insp_zero (VV p)) (insp_zero (VV p))
    (1) (-(1)) (-(1)) 0 0 0 one_ne'
    (fin8_all
      (by show (1) * 0 = (1) * 0 + (-(1)) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(1)) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(1)) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * (1) + (-(1)) * 0 + (-(1)) * (1) + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(1)) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * (1) = (1) * 0 + (-(1)) * 0 + (-(1)) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(1)) * (1) + (-(1)) * (-(1)) + 0 * 0 + 0 * 0 + 0 * 0
          ring)
      (by show (1) * 0 = (1) * 0 + (-(1)) * 0 + (-(1)) * 0 + 0 * 0 + 0 * 0 + 0 * 0
          ring))

theorem spanV (p : Prm K) (g : Good p) : ∀ kk, InSp (VV p) (ev kk) :=
  fin8_all
    (insp_congr (z' := VV p ⟨0, by decide⟩) (fin8_all rfl rfl rfl rfl rfl rfl rfl rfl) (insp_basis (VV p) ⟨0, by decide⟩))
    (insp_congr (z' := sv_e1 p) (fin8_all rfl rfl rfl rfl rfl rfl rfl rfl) (spv_e1 p g))
    (insp_congr (z' := sv_e2 p) (fin8_all rfl rfl rfl rfl rfl rfl rfl rfl) (spv_e2 p g))
    (insp_congr (z' := sv_e3 p) (fin8_all rfl rfl rfl rfl rfl rfl rfl rfl) (spv_e3 p g))
    (insp_congr (z' := sv_e4 p) (fin8_all rfl rfl rfl rfl rfl rfl rfl rfl) (spv_e4 p g))
    (insp_congr (z' := sv_e5 p) (fin8_all rfl rfl rfl rfl rfl rfl rfl rfl) (spv_e5 p g))
    (insp_congr (z' := sv_e6 p) (fin8_all rfl rfl rfl rfl rfl rfl rfl rfl) (spv_e6 p g))
    (insp_congr (z' := VV p ⟨1, by decide⟩) (fin8_all rfl rfl rfl rfl rfl rfl rfl rfl) (insp_basis (VV p) ⟨1, by decide⟩))

theorem pr_0_0 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨0, by decide⟩) (VV p ⟨0, by decide⟩) l = ab.1 * ZA p ⟨0, by decide⟩ l + ab.2 * ZB p ⟨0, by decide⟩ l :=
  incl_of_scaled (a := (1)) (b := 0) m44 one_ne'
    (fin8_all
      (by show (1) * ((1) * (1)) = (1) * (1) + 0 * 0
          ring)
      (by show (1) * ((1) * 0 + 0 * (1)) = (1) * 0 + 0 * (1)
          ring)
      (by show (1) * ((1) * 0 + 0 * 0 + 0 * (1)) = (1) * 0 + 0 * 0
          ring)
      (by show (1) * ((1) * 0 + 0 * 0 + 0 * 0 + 0 * (1)) = (1) * 0 + 0 * 0
          ring)
      (by show (1) * ((1) * 0 + 0 * (1)) = (1) * 0 + 0 * (1)
          ring)
      (by show (1) * ((1) * 0 + 0 * 0 + 0 * 0 + 0 * (1)) = (1) * 0 + 0 * 0
          ring)
      (by show (1) * ((1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * (1)) = (1) * 0 + 0 * 0
          ring)
      (by show (1) * ((1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * (1)) = (1) * 0 + 0 * 0
          ring))

theorem pr_0_1 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨0, by decide⟩) (VV p ⟨1, by decide⟩) l = ab.1 * ZA p ⟨0, by decide⟩ l + ab.2 * ZB p ⟨1, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := (1)) m44 one_ne'
    (fin8_all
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
      (by show (1) * ((1) * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0) = 0 * 0 + (1) * 0
          ring)
      (by show (1) * ((1) * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (1)
          ring))

theorem pr_0_2 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨0, by decide⟩) (VV p ⟨2, by decide⟩) l = ab.1 * ZA p ⟨0, by decide⟩ l + ab.2 * ZB p ⟨2, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (1)) m44 one_ne'
    (fin8_all
      (by show (1) * ((1) * (2)) = (2) * (1) + (1) * 0
          ring)
      (by show (1) * ((1) * (2 * p.m0) + 0 * (2)) = (2) * 0 + (1) * (2 * p.m0)
          ring)
      (by show (1) * ((1) * (p.m0 * p.m0) + 0 * (2 * p.m0) + 0 * (2)) = (2) * 0 + (1) * (p.m0 * p.m0)
          ring)
      (by show (1) * ((1) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + 0 * (p.m0 * p.m0) + 0 * (2 * p.m0) + 0 * (2)) = (2) * 0 + (1) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (1) * ((1) * (p.m0 * p.m0 + 2 * p.m0) + 0 * (2)) = (2) * 0 + (1) * (p.m0 * p.m0 + 2 * p.m0)
          ring)
      (by show (1) * ((1) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + 0 * (p.m0 * p.m0 + 2 * p.m0) + 0 * (2 * p.m0) + 0 * (2)) = (2) * 0 + (1) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (1) * ((1) * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + 0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + 0 * (p.m0 * p.m0 + 2 * p.m0) + 0 * (p.m0 * p.m0) + 0 * (2 * p.m0) + 0 * (2)) = (2) * 0 + (1) * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (1) * ((1) * (p.m0 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0) + 0 * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + 0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + 0 * (p.m0 * p.m0 + 2 * p.m0) + 0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + 0 * (p.m0 * p.m0) + 0 * (2 * p.m0) + 0 * (2)) = (2) * 0 + (1) * (p.m0 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0)
          ring))

theorem pr_0_3 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨0, by decide⟩) (VV p ⟨3, by decide⟩) l = ab.1 * ZA p ⟨0, by decide⟩ l + ab.2 * ZB p ⟨3, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (1)) m44 one_ne'
    (fin8_all
      (by show (1) * ((1) * (2)) = (2) * (1) + (1) * 0
          ring)
      (by show (1) * ((1) * (2 * p.m1) + 0 * (2)) = (2) * 0 + (1) * (2 * p.m1)
          ring)
      (by show (1) * ((1) * (p.m1 * p.m1) + 0 * (2 * p.m1) + 0 * (2)) = (2) * 0 + (1) * (p.m1 * p.m1)
          ring)
      (by show (1) * ((1) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + 0 * (p.m1 * p.m1) + 0 * (2 * p.m1) + 0 * (2)) = (2) * 0 + (1) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (1) * ((1) * (p.m1 * p.m1 + 2 * p.m1) + 0 * (2)) = (2) * 0 + (1) * (p.m1 * p.m1 + 2 * p.m1)
          ring)
      (by show (1) * ((1) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + 0 * (p.m1 * p.m1 + 2 * p.m1) + 0 * (2 * p.m1) + 0 * (2)) = (2) * 0 + (1) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (1) * ((1) * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + 0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + 0 * (p.m1 * p.m1 + 2 * p.m1) + 0 * (p.m1 * p.m1) + 0 * (2 * p.m1) + 0 * (2)) = (2) * 0 + (1) * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (1) * ((1) * (p.m1 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1) + 0 * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + 0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + 0 * (p.m1 * p.m1 + 2 * p.m1) + 0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + 0 * (p.m1 * p.m1) + 0 * (2 * p.m1) + 0 * (2)) = (2) * 0 + (1) * (p.m1 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1)
          ring))

theorem pr_0_4 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨0, by decide⟩) (VV p ⟨4, by decide⟩) l = ab.1 * ZA p ⟨0, by decide⟩ l + ab.2 * ZB p ⟨4, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (1)) m44 one_ne'
    (fin8_all
      (by show (1) * ((1) * (2)) = (2) * (1) + (1) * 0
          ring)
      (by show (1) * ((1) * (2 * p.m2) + 0 * (2)) = (2) * 0 + (1) * (2 * p.m2)
          ring)
      (by show (1) * ((1) * (p.m2 * p.m2) + 0 * (2 * p.m2) + 0 * (2)) = (2) * 0 + (1) * (p.m2 * p.m2)
          ring)
      (by show (1) * ((1) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2) + 0 * (2 * p.m2) + 0 * (2)) = (2) * 0 + (1) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (1) * ((1) * (p.m2 * p.m2 + 2 * p.m2) + 0 * (2)) = (2) * 0 + (1) * (p.m2 * p.m2 + 2 * p.m2)
          ring)
      (by show (1) * ((1) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2 + 2 * p.m2) + 0 * (2 * p.m2) + 0 * (2)) = (2) * 0 + (1) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (1) * ((1) * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2 + 2 * p.m2) + 0 * (p.m2 * p.m2) + 0 * (2 * p.m2) + 0 * (2)) = (2) * 0 + (1) * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (1) * ((1) * (p.m2 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2 + 2 * p.m2) + 0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2) + 0 * (2 * p.m2) + 0 * (2)) = (2) * 0 + (1) * (p.m2 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2)
          ring))

theorem pr_0_5 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨0, by decide⟩) (VV p ⟨5, by decide⟩) l = ab.1 * ZA p ⟨0, by decide⟩ l + ab.2 * ZB p ⟨5, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := (1)) m44 one_ne'
    (fin8_all
      (by show (1) * ((1) * 0) = 0 * (1) + (1) * 0
          ring)
      (by show (1) * ((1) * 0 + 0 * 0) = 0 * 0 + (1) * 0
          ring)
      (by show (1) * ((1) * (1) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (1)
          ring)
      (by show (1) * ((1) * (p.s0) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (p.s0)
          ring)
      (by show (1) * ((1) * (-(1)) + 0 * 0) = 0 * 0 + (1) * (-(1))
          ring)
      (by show (1) * ((1) * (-(p.s0)) + 0 * (-(1)) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (-(p.s0))
          ring)
      (by show (1) * ((1) * (-(p.s0 * p.s0) - p.s0) + 0 * (-(p.s0)) + 0 * (-(1)) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (-(p.s0 * p.s0) - p.s0)
          ring)
      (by show (1) * ((1) * (-(p.s0 * p.s0 * p.s0) - 2 * p.s0 * p.s0) + 0 * (-(p.s0 * p.s0) - p.s0) + 0 * (-(p.s0)) + 0 * (-(1)) + 0 * (p.s0) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (-(p.s0 * p.s0 * p.s0) - 2 * p.s0 * p.s0)
          ring))

theorem pr_0_6 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨0, by decide⟩) (VV p ⟨6, by decide⟩) l = ab.1 * ZA p ⟨0, by decide⟩ l + ab.2 * ZB p ⟨6, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := (1)) m44 one_ne'
    (fin8_all
      (by show (1) * ((1) * 0) = 0 * (1) + (1) * 0
          ring)
      (by show (1) * ((1) * 0 + 0 * 0) = 0 * 0 + (1) * 0
          ring)
      (by show (1) * ((1) * (1) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (1)
          ring)
      (by show (1) * ((1) * (p.s1) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (p.s1)
          ring)
      (by show (1) * ((1) * (-(1)) + 0 * 0) = 0 * 0 + (1) * (-(1))
          ring)
      (by show (1) * ((1) * (-(p.s1)) + 0 * (-(1)) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (-(p.s1))
          ring)
      (by show (1) * ((1) * (-(p.s1 * p.s1) - p.s1) + 0 * (-(p.s1)) + 0 * (-(1)) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (-(p.s1 * p.s1) - p.s1)
          ring)
      (by show (1) * ((1) * (-(p.s1 * p.s1 * p.s1) - 2 * p.s1 * p.s1) + 0 * (-(p.s1 * p.s1) - p.s1) + 0 * (-(p.s1)) + 0 * (-(1)) + 0 * (p.s1) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (-(p.s1 * p.s1 * p.s1) - 2 * p.s1 * p.s1)
          ring))

theorem pr_0_7 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨0, by decide⟩) (VV p ⟨7, by decide⟩) l = ab.1 * ZA p ⟨0, by decide⟩ l + ab.2 * ZB p ⟨7, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := (1)) m44 one_ne'
    (fin8_all
      (by show (1) * ((1) * 0) = 0 * (1) + (1) * 0
          ring)
      (by show (1) * ((1) * 0 + 0 * 0) = 0 * 0 + (1) * 0
          ring)
      (by show (1) * ((1) * (1) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (1)
          ring)
      (by show (1) * ((1) * (p.s2) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (p.s2)
          ring)
      (by show (1) * ((1) * (-(1)) + 0 * 0) = 0 * 0 + (1) * (-(1))
          ring)
      (by show (1) * ((1) * (-(p.s2)) + 0 * (-(1)) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (-(p.s2))
          ring)
      (by show (1) * ((1) * (-(p.s2 * p.s2) - p.s2) + 0 * (-(p.s2)) + 0 * (-(1)) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (-(p.s2 * p.s2) - p.s2)
          ring)
      (by show (1) * ((1) * (-(p.s2 * p.s2 * p.s2) - 2 * p.s2 * p.s2) + 0 * (-(p.s2 * p.s2) - p.s2) + 0 * (-(p.s2)) + 0 * (-(1)) + 0 * (p.s2) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + (1) * (-(p.s2 * p.s2 * p.s2) - 2 * p.s2 * p.s2)
          ring))

theorem pr_1_0 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨1, by decide⟩) (VV p ⟨0, by decide⟩) l = ab.1 * ZA p ⟨1, by decide⟩ l + ab.2 * ZB p ⟨0, by decide⟩ l :=
  incl_of_scaled (a := (1)) (b := 0) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * (1)) = (1) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * (1)) = (1) * 0 + 0 * (1)
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + 0 * (1)) = (1) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + 0 * 0 + 0 * (1)) = (1) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * (1)) = (1) * 0 + 0 * (1)
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + 0 * 0 + 0 * (1)) = (1) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * (1)) = (1) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + (1) * (1)) = (1) * (1) + 0 * 0
          ring))

theorem pr_1_1 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨1, by decide⟩) (VV p ⟨1, by decide⟩) l = ab.1 * ZA p ⟨1, by decide⟩ l + ab.2 * ZB p ⟨1, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m44 one_ne'
    (fin8_all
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
      (by show (1) * (0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * (1) + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + (1) * 0) = 0 * (1) + 0 * (1)
          ring))

theorem pr_1_2 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨1, by decide⟩) (VV p ⟨2, by decide⟩) l = ab.1 * ZA p ⟨1, by decide⟩ l + ab.2 * ZB p ⟨2, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := 0) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * (2)) = (2) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * (2 * p.m0) + 0 * (2)) = (2) * 0 + 0 * (2 * p.m0)
          ring)
      (by show (1) * (0 * (p.m0 * p.m0) + 0 * (2 * p.m0) + 0 * (2)) = (2) * 0 + 0 * (p.m0 * p.m0)
          ring)
      (by show (1) * (0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + 0 * (p.m0 * p.m0) + 0 * (2 * p.m0) + 0 * (2)) = (2) * 0 + 0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (1) * (0 * (p.m0 * p.m0 + 2 * p.m0) + 0 * (2)) = (2) * 0 + 0 * (p.m0 * p.m0 + 2 * p.m0)
          ring)
      (by show (1) * (0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + 0 * (p.m0 * p.m0 + 2 * p.m0) + 0 * (2 * p.m0) + 0 * (2)) = (2) * 0 + 0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (1) * (0 * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + 0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + 0 * (p.m0 * p.m0 + 2 * p.m0) + 0 * (p.m0 * p.m0) + 0 * (2 * p.m0) + 0 * (2)) = (2) * 0 + 0 * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (1) * (0 * (p.m0 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0) + 0 * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + 0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + 0 * (p.m0 * p.m0 + 2 * p.m0) + 0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + 0 * (p.m0 * p.m0) + 0 * (2 * p.m0) + (1) * (2)) = (2) * (1) + 0 * (p.m0 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0)
          ring))

theorem pr_1_3 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨1, by decide⟩) (VV p ⟨3, by decide⟩) l = ab.1 * ZA p ⟨1, by decide⟩ l + ab.2 * ZB p ⟨3, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := 0) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * (2)) = (2) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * (2 * p.m1) + 0 * (2)) = (2) * 0 + 0 * (2 * p.m1)
          ring)
      (by show (1) * (0 * (p.m1 * p.m1) + 0 * (2 * p.m1) + 0 * (2)) = (2) * 0 + 0 * (p.m1 * p.m1)
          ring)
      (by show (1) * (0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + 0 * (p.m1 * p.m1) + 0 * (2 * p.m1) + 0 * (2)) = (2) * 0 + 0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (1) * (0 * (p.m1 * p.m1 + 2 * p.m1) + 0 * (2)) = (2) * 0 + 0 * (p.m1 * p.m1 + 2 * p.m1)
          ring)
      (by show (1) * (0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + 0 * (p.m1 * p.m1 + 2 * p.m1) + 0 * (2 * p.m1) + 0 * (2)) = (2) * 0 + 0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (1) * (0 * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + 0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + 0 * (p.m1 * p.m1 + 2 * p.m1) + 0 * (p.m1 * p.m1) + 0 * (2 * p.m1) + 0 * (2)) = (2) * 0 + 0 * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (1) * (0 * (p.m1 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1) + 0 * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + 0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + 0 * (p.m1 * p.m1 + 2 * p.m1) + 0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + 0 * (p.m1 * p.m1) + 0 * (2 * p.m1) + (1) * (2)) = (2) * (1) + 0 * (p.m1 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1)
          ring))

theorem pr_1_4 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨1, by decide⟩) (VV p ⟨4, by decide⟩) l = ab.1 * ZA p ⟨1, by decide⟩ l + ab.2 * ZB p ⟨4, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := 0) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * (2)) = (2) * 0 + 0 * 0
          ring)
      (by show (1) * (0 * (2 * p.m2) + 0 * (2)) = (2) * 0 + 0 * (2 * p.m2)
          ring)
      (by show (1) * (0 * (p.m2 * p.m2) + 0 * (2 * p.m2) + 0 * (2)) = (2) * 0 + 0 * (p.m2 * p.m2)
          ring)
      (by show (1) * (0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2) + 0 * (2 * p.m2) + 0 * (2)) = (2) * 0 + 0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (1) * (0 * (p.m2 * p.m2 + 2 * p.m2) + 0 * (2)) = (2) * 0 + 0 * (p.m2 * p.m2 + 2 * p.m2)
          ring)
      (by show (1) * (0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2 + 2 * p.m2) + 0 * (2 * p.m2) + 0 * (2)) = (2) * 0 + 0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (1) * (0 * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2 + 2 * p.m2) + 0 * (p.m2 * p.m2) + 0 * (2 * p.m2) + 0 * (2)) = (2) * 0 + 0 * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (1) * (0 * (p.m2 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2 + 2 * p.m2) + 0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2) + 0 * (2 * p.m2) + (1) * (2)) = (2) * (1) + 0 * (p.m2 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2)
          ring))

theorem pr_1_5 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨1, by decide⟩) (VV p ⟨5, by decide⟩) l = ab.1 * ZA p ⟨1, by decide⟩ l + ab.2 * ZB p ⟨5, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (1)
          ring)
      (by show (1) * (0 * (p.s0) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (p.s0)
          ring)
      (by show (1) * (0 * (-(1)) + 0 * 0) = 0 * 0 + 0 * (-(1))
          ring)
      (by show (1) * (0 * (-(p.s0)) + 0 * (-(1)) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (-(p.s0))
          ring)
      (by show (1) * (0 * (-(p.s0 * p.s0) - p.s0) + 0 * (-(p.s0)) + 0 * (-(1)) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (-(p.s0 * p.s0) - p.s0)
          ring)
      (by show (1) * (0 * (-(p.s0 * p.s0 * p.s0) - 2 * p.s0 * p.s0) + 0 * (-(p.s0 * p.s0) - p.s0) + 0 * (-(p.s0)) + 0 * (-(1)) + 0 * (p.s0) + 0 * (1) + 0 * 0 + (1) * 0) = 0 * (1) + 0 * (-(p.s0 * p.s0 * p.s0) - 2 * p.s0 * p.s0)
          ring))

theorem pr_1_6 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨1, by decide⟩) (VV p ⟨6, by decide⟩) l = ab.1 * ZA p ⟨1, by decide⟩ l + ab.2 * ZB p ⟨6, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (1)
          ring)
      (by show (1) * (0 * (p.s1) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (p.s1)
          ring)
      (by show (1) * (0 * (-(1)) + 0 * 0) = 0 * 0 + 0 * (-(1))
          ring)
      (by show (1) * (0 * (-(p.s1)) + 0 * (-(1)) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (-(p.s1))
          ring)
      (by show (1) * (0 * (-(p.s1 * p.s1) - p.s1) + 0 * (-(p.s1)) + 0 * (-(1)) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (-(p.s1 * p.s1) - p.s1)
          ring)
      (by show (1) * (0 * (-(p.s1 * p.s1 * p.s1) - 2 * p.s1 * p.s1) + 0 * (-(p.s1 * p.s1) - p.s1) + 0 * (-(p.s1)) + 0 * (-(1)) + 0 * (p.s1) + 0 * (1) + 0 * 0 + (1) * 0) = 0 * (1) + 0 * (-(p.s1 * p.s1 * p.s1) - 2 * p.s1 * p.s1)
          ring))

theorem pr_1_7 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨1, by decide⟩) (VV p ⟨7, by decide⟩) l = ab.1 * ZA p ⟨1, by decide⟩ l + ab.2 * ZB p ⟨7, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (1)
          ring)
      (by show (1) * (0 * (p.s2) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (p.s2)
          ring)
      (by show (1) * (0 * (-(1)) + 0 * 0) = 0 * 0 + 0 * (-(1))
          ring)
      (by show (1) * (0 * (-(p.s2)) + 0 * (-(1)) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (-(p.s2))
          ring)
      (by show (1) * (0 * (-(p.s2 * p.s2) - p.s2) + 0 * (-(p.s2)) + 0 * (-(1)) + 0 * (1) + 0 * 0 + 0 * 0) = 0 * 0 + 0 * (-(p.s2 * p.s2) - p.s2)
          ring)
      (by show (1) * (0 * (-(p.s2 * p.s2 * p.s2) - 2 * p.s2 * p.s2) + 0 * (-(p.s2 * p.s2) - p.s2) + 0 * (-(p.s2)) + 0 * (-(1)) + 0 * (p.s2) + 0 * (1) + 0 * 0 + (1) * 0) = 0 * (1) + 0 * (-(p.s2 * p.s2 * p.s2) - 2 * p.s2 * p.s2)
          ring))

theorem pr_2_0 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨2, by decide⟩) (VV p ⟨0, by decide⟩) l = ab.1 * ZA p ⟨2, by decide⟩ l + ab.2 * ZB p ⟨0, by decide⟩ l :=
  incl_of_scaled (a := (p.t0 + 2)) (b := (2)) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * (1)) = (p.t0 + 2) * 0 + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * (1)) = (p.t0 + 2) * 0 + (2) * (1)
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t0 + 2) * (1)) = (p.t0 + 2) * (1) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t0 + 2) * 0 + (p.t0 * p.t0 + 2 * p.t0) * (1)) = (p.t0 + 2) * (p.t0) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (-(p.t0)) * (1)) = (p.t0 + 2) * (-(1)) + (2) * (1)
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (-(p.t0)) * 0 + (-(p.t0 * p.t0) - 2 * p.t0) * (1)) = (p.t0 + 2) * (-(p.t0)) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t0 + 2) * 0 + (-(p.t0)) * 0 + (-(p.t0 * p.t0) - 2 * p.t0) * 0 + (-(p.t0 * p.t0 * p.t0) - 3 * p.t0 * p.t0 - 2 * p.t0) * (1)) = (p.t0 + 2) * (-(p.t0 * p.t0) - p.t0) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t0 + 2) * 0 + (p.t0 * p.t0 + 2 * p.t0) * 0 + (-(p.t0)) * 0 + (-(p.t0 * p.t0) - 2 * p.t0) * 0 + (-(p.t0 * p.t0 * p.t0) - 3 * p.t0 * p.t0 - 2 * p.t0) * 0 + (-(p.t0 * p.t0 * p.t0 * p.t0) - 4 * p.t0 * p.t0 * p.t0 - 4 * p.t0 * p.t0) * (1)) = (p.t0 + 2) * (-(p.t0 * p.t0 * p.t0) - 2 * p.t0 * p.t0) + (2) * 0
          ring))

theorem pr_2_1 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨2, by decide⟩) (VV p ⟨1, by decide⟩) l = ab.1 * ZA p ⟨2, by decide⟩ l + ab.2 * ZB p ⟨1, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t0 + 2) * 0) = 0 * (1) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t0 + 2) * 0 + (p.t0 * p.t0 + 2 * p.t0) * 0) = 0 * (p.t0) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (-(p.t0)) * 0) = 0 * (-(1)) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (-(p.t0)) * 0 + (-(p.t0 * p.t0) - 2 * p.t0) * 0) = 0 * (-(p.t0)) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t0 + 2) * 0 + (-(p.t0)) * 0 + (-(p.t0 * p.t0) - 2 * p.t0) * 0 + (-(p.t0 * p.t0 * p.t0) - 3 * p.t0 * p.t0 - 2 * p.t0) * 0) = 0 * (-(p.t0 * p.t0) - p.t0) + 0 * 0
          ring)
      (by show (1) * (0 * (1) + (2) * 0 + (p.t0 + 2) * 0 + (p.t0 * p.t0 + 2 * p.t0) * 0 + (-(p.t0)) * 0 + (-(p.t0 * p.t0) - 2 * p.t0) * 0 + (-(p.t0 * p.t0 * p.t0) - 3 * p.t0 * p.t0 - 2 * p.t0) * 0 + (-(p.t0 * p.t0 * p.t0 * p.t0) - 4 * p.t0 * p.t0 * p.t0 - 4 * p.t0 * p.t0) * 0) = 0 * (-(p.t0 * p.t0 * p.t0) - 2 * p.t0 * p.t0) + 0 * (1)
          ring))

theorem pr_2_2 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨2, by decide⟩) (VV p ⟨2, by decide⟩) l = ab.1 * ZA p ⟨2, by decide⟩ l + ab.2 * ZB p ⟨2, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.t0 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0)) (b := (2)) m44 g.d0
    (fin8_all
      (by show (p.m0) * (0 * (2)) = (2 * p.t0 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * 0 + (2) * 0
          ring)
      (by show (p.m0) * (0 * (2 * p.m0) + (2) * (2)) = (2 * p.t0 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * 0 + (2) * (2 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0) + (2) * (2 * p.m0) + (p.t0 + 2) * (2)) = (2 * p.t0 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (1) + (2) * (p.m0 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (2) * (p.m0 * p.m0) + (p.t0 + 2) * (2 * p.m0) + (p.t0 * p.t0 + 2 * p.t0) * (2)) = (2 * p.t0 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (p.t0) + (2) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 + 2 * p.m0) + (-(p.t0)) * (2)) = (2 * p.t0 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (-(1)) + (2) * (p.m0 * p.m0 + 2 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (2) * (p.m0 * p.m0 + 2 * p.m0) + (-(p.t0)) * (2 * p.m0) + (-(p.t0 * p.t0) - 2 * p.t0) * (2)) = (2 * p.t0 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (-(p.t0)) + (2) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (2) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (p.t0 + 2) * (p.m0 * p.m0 + 2 * p.m0) + (-(p.t0)) * (p.m0 * p.m0) + (-(p.t0 * p.t0) - 2 * p.t0) * (2 * p.m0) + (-(p.t0 * p.t0 * p.t0) - 3 * p.t0 * p.t0 - 2 * p.t0) * (2)) = (2 * p.t0 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (-(p.t0 * p.t0) - p.t0) + (2) * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0) + (2) * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (p.t0 + 2) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (p.t0 * p.t0 + 2 * p.t0) * (p.m0 * p.m0 + 2 * p.m0) + (-(p.t0)) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (-(p.t0 * p.t0) - 2 * p.t0) * (p.m0 * p.m0) + (-(p.t0 * p.t0 * p.t0) - 3 * p.t0 * p.t0 - 2 * p.t0) * (2 * p.m0) + (-(p.t0 * p.t0 * p.t0 * p.t0) - 4 * p.t0 * p.t0 * p.t0 - 4 * p.t0 * p.t0) * (2)) = (2 * p.t0 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (-(p.t0 * p.t0 * p.t0) - 2 * p.t0 * p.t0) + (2) * (p.m0 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0)
          ring))

theorem pr_2_3 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨2, by decide⟩) (VV p ⟨3, by decide⟩) l = ab.1 * ZA p ⟨2, by decide⟩ l + ab.2 * ZB p ⟨3, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.t0 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1)) (b := (2)) m44 g.d1
    (fin8_all
      (by show (p.m1) * (0 * (2)) = (2 * p.t0 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * 0 + (2) * 0
          ring)
      (by show (p.m1) * (0 * (2 * p.m1) + (2) * (2)) = (2 * p.t0 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * 0 + (2) * (2 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1) + (2) * (2 * p.m1) + (p.t0 + 2) * (2)) = (2 * p.t0 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (1) + (2) * (p.m1 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (2) * (p.m1 * p.m1) + (p.t0 + 2) * (2 * p.m1) + (p.t0 * p.t0 + 2 * p.t0) * (2)) = (2 * p.t0 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (p.t0) + (2) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 + 2 * p.m1) + (-(p.t0)) * (2)) = (2 * p.t0 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (-(1)) + (2) * (p.m1 * p.m1 + 2 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (2) * (p.m1 * p.m1 + 2 * p.m1) + (-(p.t0)) * (2 * p.m1) + (-(p.t0 * p.t0) - 2 * p.t0) * (2)) = (2 * p.t0 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (-(p.t0)) + (2) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (2) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (p.t0 + 2) * (p.m1 * p.m1 + 2 * p.m1) + (-(p.t0)) * (p.m1 * p.m1) + (-(p.t0 * p.t0) - 2 * p.t0) * (2 * p.m1) + (-(p.t0 * p.t0 * p.t0) - 3 * p.t0 * p.t0 - 2 * p.t0) * (2)) = (2 * p.t0 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (-(p.t0 * p.t0) - p.t0) + (2) * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1) + (2) * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (p.t0 + 2) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (p.t0 * p.t0 + 2 * p.t0) * (p.m1 * p.m1 + 2 * p.m1) + (-(p.t0)) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (-(p.t0 * p.t0) - 2 * p.t0) * (p.m1 * p.m1) + (-(p.t0 * p.t0 * p.t0) - 3 * p.t0 * p.t0 - 2 * p.t0) * (2 * p.m1) + (-(p.t0 * p.t0 * p.t0 * p.t0) - 4 * p.t0 * p.t0 * p.t0 - 4 * p.t0 * p.t0) * (2)) = (2 * p.t0 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (-(p.t0 * p.t0 * p.t0) - 2 * p.t0 * p.t0) + (2) * (p.m1 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1)
          ring))

theorem pr_2_4 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨2, by decide⟩) (VV p ⟨4, by decide⟩) l = ab.1 * ZA p ⟨2, by decide⟩ l + ab.2 * ZB p ⟨4, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.t0 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2)) (b := (2)) m44 g.d2
    (fin8_all
      (by show (p.m2) * (0 * (2)) = (2 * p.t0 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * 0 + (2) * 0
          ring)
      (by show (p.m2) * (0 * (2 * p.m2) + (2) * (2)) = (2 * p.t0 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * 0 + (2) * (2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2) + (2) * (2 * p.m2) + (p.t0 + 2) * (2)) = (2 * p.t0 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (1) + (2) * (p.m2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (2) * (p.m2 * p.m2) + (p.t0 + 2) * (2 * p.m2) + (p.t0 * p.t0 + 2 * p.t0) * (2)) = (2 * p.t0 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (p.t0) + (2) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 + 2 * p.m2) + (-(p.t0)) * (2)) = (2 * p.t0 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (-(1)) + (2) * (p.m2 * p.m2 + 2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (2) * (p.m2 * p.m2 + 2 * p.m2) + (-(p.t0)) * (2 * p.m2) + (-(p.t0 * p.t0) - 2 * p.t0) * (2)) = (2 * p.t0 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (-(p.t0)) + (2) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (2) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (p.t0 + 2) * (p.m2 * p.m2 + 2 * p.m2) + (-(p.t0)) * (p.m2 * p.m2) + (-(p.t0 * p.t0) - 2 * p.t0) * (2 * p.m2) + (-(p.t0 * p.t0 * p.t0) - 3 * p.t0 * p.t0 - 2 * p.t0) * (2)) = (2 * p.t0 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (-(p.t0 * p.t0) - p.t0) + (2) * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2) + (2) * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (p.t0 + 2) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (p.t0 * p.t0 + 2 * p.t0) * (p.m2 * p.m2 + 2 * p.m2) + (-(p.t0)) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (-(p.t0 * p.t0) - 2 * p.t0) * (p.m2 * p.m2) + (-(p.t0 * p.t0 * p.t0) - 3 * p.t0 * p.t0 - 2 * p.t0) * (2 * p.m2) + (-(p.t0 * p.t0 * p.t0 * p.t0) - 4 * p.t0 * p.t0 * p.t0 - 4 * p.t0 * p.t0) * (2)) = (2 * p.t0 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (-(p.t0 * p.t0 * p.t0) - 2 * p.t0 * p.t0) + (2) * (p.m2 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2)
          ring))

theorem pr_2_5 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨2, by decide⟩) (VV p ⟨5, by decide⟩) l = ab.1 * ZA p ⟨2, by decide⟩ l + ab.2 * ZB p ⟨5, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (-(2))) m44 g.d3
    (fin8_all
      (by show (p.t0 - p.s0) * (0 * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t0 - p.s0) * (0 * 0 + (2) * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t0 - p.s0) * (0 * (1) + (2) * 0 + (p.t0 + 2) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.t0 - p.s0) * (0 * (p.s0) + (2) * (1) + (p.t0 + 2) * 0 + (p.t0 * p.t0 + 2 * p.t0) * 0) = (2) * (p.t0) + (-(2)) * (p.s0)
          ring)
      (by show (p.t0 - p.s0) * (0 * (-(1)) + (-(p.t0)) * 0) = (2) * (-(1)) + (-(2)) * (-(1))
          ring)
      (by show (p.t0 - p.s0) * (0 * (-(p.s0)) + (2) * (-(1)) + (-(p.t0)) * 0 + (-(p.t0 * p.t0) - 2 * p.t0) * 0) = (2) * (-(p.t0)) + (-(2)) * (-(p.s0))
          ring)
      (by show (p.t0 - p.s0) * (0 * (-(p.s0 * p.s0) - p.s0) + (2) * (-(p.s0)) + (p.t0 + 2) * (-(1)) + (-(p.t0)) * (1) + (-(p.t0 * p.t0) - 2 * p.t0) * 0 + (-(p.t0 * p.t0 * p.t0) - 3 * p.t0 * p.t0 - 2 * p.t0) * 0) = (2) * (-(p.t0 * p.t0) - p.t0) + (-(2)) * (-(p.s0 * p.s0) - p.s0)
          ring)
      (by show (p.t0 - p.s0) * (0 * (-(p.s0 * p.s0 * p.s0) - 2 * p.s0 * p.s0) + (2) * (-(p.s0 * p.s0) - p.s0) + (p.t0 + 2) * (-(p.s0)) + (p.t0 * p.t0 + 2 * p.t0) * (-(1)) + (-(p.t0)) * (p.s0) + (-(p.t0 * p.t0) - 2 * p.t0) * (1) + (-(p.t0 * p.t0 * p.t0) - 3 * p.t0 * p.t0 - 2 * p.t0) * 0 + (-(p.t0 * p.t0 * p.t0 * p.t0) - 4 * p.t0 * p.t0 * p.t0 - 4 * p.t0 * p.t0) * 0) = (2) * (-(p.t0 * p.t0 * p.t0) - 2 * p.t0 * p.t0) + (-(2)) * (-(p.s0 * p.s0 * p.s0) - 2 * p.s0 * p.s0)
          ring))

theorem pr_2_6 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨2, by decide⟩) (VV p ⟨6, by decide⟩) l = ab.1 * ZA p ⟨2, by decide⟩ l + ab.2 * ZB p ⟨6, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (-(2))) m44 g.d4
    (fin8_all
      (by show (p.t0 - p.s1) * (0 * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t0 - p.s1) * (0 * 0 + (2) * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t0 - p.s1) * (0 * (1) + (2) * 0 + (p.t0 + 2) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.t0 - p.s1) * (0 * (p.s1) + (2) * (1) + (p.t0 + 2) * 0 + (p.t0 * p.t0 + 2 * p.t0) * 0) = (2) * (p.t0) + (-(2)) * (p.s1)
          ring)
      (by show (p.t0 - p.s1) * (0 * (-(1)) + (-(p.t0)) * 0) = (2) * (-(1)) + (-(2)) * (-(1))
          ring)
      (by show (p.t0 - p.s1) * (0 * (-(p.s1)) + (2) * (-(1)) + (-(p.t0)) * 0 + (-(p.t0 * p.t0) - 2 * p.t0) * 0) = (2) * (-(p.t0)) + (-(2)) * (-(p.s1))
          ring)
      (by show (p.t0 - p.s1) * (0 * (-(p.s1 * p.s1) - p.s1) + (2) * (-(p.s1)) + (p.t0 + 2) * (-(1)) + (-(p.t0)) * (1) + (-(p.t0 * p.t0) - 2 * p.t0) * 0 + (-(p.t0 * p.t0 * p.t0) - 3 * p.t0 * p.t0 - 2 * p.t0) * 0) = (2) * (-(p.t0 * p.t0) - p.t0) + (-(2)) * (-(p.s1 * p.s1) - p.s1)
          ring)
      (by show (p.t0 - p.s1) * (0 * (-(p.s1 * p.s1 * p.s1) - 2 * p.s1 * p.s1) + (2) * (-(p.s1 * p.s1) - p.s1) + (p.t0 + 2) * (-(p.s1)) + (p.t0 * p.t0 + 2 * p.t0) * (-(1)) + (-(p.t0)) * (p.s1) + (-(p.t0 * p.t0) - 2 * p.t0) * (1) + (-(p.t0 * p.t0 * p.t0) - 3 * p.t0 * p.t0 - 2 * p.t0) * 0 + (-(p.t0 * p.t0 * p.t0 * p.t0) - 4 * p.t0 * p.t0 * p.t0 - 4 * p.t0 * p.t0) * 0) = (2) * (-(p.t0 * p.t0 * p.t0) - 2 * p.t0 * p.t0) + (-(2)) * (-(p.s1 * p.s1 * p.s1) - 2 * p.s1 * p.s1)
          ring))

theorem pr_2_7 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨2, by decide⟩) (VV p ⟨7, by decide⟩) l = ab.1 * ZA p ⟨2, by decide⟩ l + ab.2 * ZB p ⟨7, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (-(2))) m44 g.d5
    (fin8_all
      (by show (p.t0 - p.s2) * (0 * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t0 - p.s2) * (0 * 0 + (2) * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t0 - p.s2) * (0 * (1) + (2) * 0 + (p.t0 + 2) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.t0 - p.s2) * (0 * (p.s2) + (2) * (1) + (p.t0 + 2) * 0 + (p.t0 * p.t0 + 2 * p.t0) * 0) = (2) * (p.t0) + (-(2)) * (p.s2)
          ring)
      (by show (p.t0 - p.s2) * (0 * (-(1)) + (-(p.t0)) * 0) = (2) * (-(1)) + (-(2)) * (-(1))
          ring)
      (by show (p.t0 - p.s2) * (0 * (-(p.s2)) + (2) * (-(1)) + (-(p.t0)) * 0 + (-(p.t0 * p.t0) - 2 * p.t0) * 0) = (2) * (-(p.t0)) + (-(2)) * (-(p.s2))
          ring)
      (by show (p.t0 - p.s2) * (0 * (-(p.s2 * p.s2) - p.s2) + (2) * (-(p.s2)) + (p.t0 + 2) * (-(1)) + (-(p.t0)) * (1) + (-(p.t0 * p.t0) - 2 * p.t0) * 0 + (-(p.t0 * p.t0 * p.t0) - 3 * p.t0 * p.t0 - 2 * p.t0) * 0) = (2) * (-(p.t0 * p.t0) - p.t0) + (-(2)) * (-(p.s2 * p.s2) - p.s2)
          ring)
      (by show (p.t0 - p.s2) * (0 * (-(p.s2 * p.s2 * p.s2) - 2 * p.s2 * p.s2) + (2) * (-(p.s2 * p.s2) - p.s2) + (p.t0 + 2) * (-(p.s2)) + (p.t0 * p.t0 + 2 * p.t0) * (-(1)) + (-(p.t0)) * (p.s2) + (-(p.t0 * p.t0) - 2 * p.t0) * (1) + (-(p.t0 * p.t0 * p.t0) - 3 * p.t0 * p.t0 - 2 * p.t0) * 0 + (-(p.t0 * p.t0 * p.t0 * p.t0) - 4 * p.t0 * p.t0 * p.t0 - 4 * p.t0 * p.t0) * 0) = (2) * (-(p.t0 * p.t0 * p.t0) - 2 * p.t0 * p.t0) + (-(2)) * (-(p.s2 * p.s2 * p.s2) - 2 * p.s2 * p.s2)
          ring))

theorem pr_3_0 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨3, by decide⟩) (VV p ⟨0, by decide⟩) l = ab.1 * ZA p ⟨3, by decide⟩ l + ab.2 * ZB p ⟨0, by decide⟩ l :=
  incl_of_scaled (a := (p.t1 + 2)) (b := (2)) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * (1)) = (p.t1 + 2) * 0 + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * (1)) = (p.t1 + 2) * 0 + (2) * (1)
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t1 + 2) * (1)) = (p.t1 + 2) * (1) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t1 + 2) * 0 + (p.t1 * p.t1 + 2 * p.t1) * (1)) = (p.t1 + 2) * (p.t1) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (-(p.t1)) * (1)) = (p.t1 + 2) * (-(1)) + (2) * (1)
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (-(p.t1)) * 0 + (-(p.t1 * p.t1) - 2 * p.t1) * (1)) = (p.t1 + 2) * (-(p.t1)) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t1 + 2) * 0 + (-(p.t1)) * 0 + (-(p.t1 * p.t1) - 2 * p.t1) * 0 + (-(p.t1 * p.t1 * p.t1) - 3 * p.t1 * p.t1 - 2 * p.t1) * (1)) = (p.t1 + 2) * (-(p.t1 * p.t1) - p.t1) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t1 + 2) * 0 + (p.t1 * p.t1 + 2 * p.t1) * 0 + (-(p.t1)) * 0 + (-(p.t1 * p.t1) - 2 * p.t1) * 0 + (-(p.t1 * p.t1 * p.t1) - 3 * p.t1 * p.t1 - 2 * p.t1) * 0 + (-(p.t1 * p.t1 * p.t1 * p.t1) - 4 * p.t1 * p.t1 * p.t1 - 4 * p.t1 * p.t1) * (1)) = (p.t1 + 2) * (-(p.t1 * p.t1 * p.t1) - 2 * p.t1 * p.t1) + (2) * 0
          ring))

theorem pr_3_1 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨3, by decide⟩) (VV p ⟨1, by decide⟩) l = ab.1 * ZA p ⟨3, by decide⟩ l + ab.2 * ZB p ⟨1, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t1 + 2) * 0) = 0 * (1) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t1 + 2) * 0 + (p.t1 * p.t1 + 2 * p.t1) * 0) = 0 * (p.t1) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (-(p.t1)) * 0) = 0 * (-(1)) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (-(p.t1)) * 0 + (-(p.t1 * p.t1) - 2 * p.t1) * 0) = 0 * (-(p.t1)) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t1 + 2) * 0 + (-(p.t1)) * 0 + (-(p.t1 * p.t1) - 2 * p.t1) * 0 + (-(p.t1 * p.t1 * p.t1) - 3 * p.t1 * p.t1 - 2 * p.t1) * 0) = 0 * (-(p.t1 * p.t1) - p.t1) + 0 * 0
          ring)
      (by show (1) * (0 * (1) + (2) * 0 + (p.t1 + 2) * 0 + (p.t1 * p.t1 + 2 * p.t1) * 0 + (-(p.t1)) * 0 + (-(p.t1 * p.t1) - 2 * p.t1) * 0 + (-(p.t1 * p.t1 * p.t1) - 3 * p.t1 * p.t1 - 2 * p.t1) * 0 + (-(p.t1 * p.t1 * p.t1 * p.t1) - 4 * p.t1 * p.t1 * p.t1 - 4 * p.t1 * p.t1) * 0) = 0 * (-(p.t1 * p.t1 * p.t1) - 2 * p.t1 * p.t1) + 0 * (1)
          ring))

theorem pr_3_2 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨3, by decide⟩) (VV p ⟨2, by decide⟩) l = ab.1 * ZA p ⟨3, by decide⟩ l + ab.2 * ZB p ⟨2, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.t1 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0)) (b := (2)) m44 g.d0
    (fin8_all
      (by show (p.m0) * (0 * (2)) = (2 * p.t1 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * 0 + (2) * 0
          ring)
      (by show (p.m0) * (0 * (2 * p.m0) + (2) * (2)) = (2 * p.t1 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * 0 + (2) * (2 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0) + (2) * (2 * p.m0) + (p.t1 + 2) * (2)) = (2 * p.t1 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (1) + (2) * (p.m0 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (2) * (p.m0 * p.m0) + (p.t1 + 2) * (2 * p.m0) + (p.t1 * p.t1 + 2 * p.t1) * (2)) = (2 * p.t1 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (p.t1) + (2) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 + 2 * p.m0) + (-(p.t1)) * (2)) = (2 * p.t1 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (-(1)) + (2) * (p.m0 * p.m0 + 2 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (2) * (p.m0 * p.m0 + 2 * p.m0) + (-(p.t1)) * (2 * p.m0) + (-(p.t1 * p.t1) - 2 * p.t1) * (2)) = (2 * p.t1 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (-(p.t1)) + (2) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (2) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (p.t1 + 2) * (p.m0 * p.m0 + 2 * p.m0) + (-(p.t1)) * (p.m0 * p.m0) + (-(p.t1 * p.t1) - 2 * p.t1) * (2 * p.m0) + (-(p.t1 * p.t1 * p.t1) - 3 * p.t1 * p.t1 - 2 * p.t1) * (2)) = (2 * p.t1 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (-(p.t1 * p.t1) - p.t1) + (2) * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0) + (2) * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (p.t1 + 2) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (p.t1 * p.t1 + 2 * p.t1) * (p.m0 * p.m0 + 2 * p.m0) + (-(p.t1)) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (-(p.t1 * p.t1) - 2 * p.t1) * (p.m0 * p.m0) + (-(p.t1 * p.t1 * p.t1) - 3 * p.t1 * p.t1 - 2 * p.t1) * (2 * p.m0) + (-(p.t1 * p.t1 * p.t1 * p.t1) - 4 * p.t1 * p.t1 * p.t1 - 4 * p.t1 * p.t1) * (2)) = (2 * p.t1 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (-(p.t1 * p.t1 * p.t1) - 2 * p.t1 * p.t1) + (2) * (p.m0 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0)
          ring))

theorem pr_3_3 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨3, by decide⟩) (VV p ⟨3, by decide⟩) l = ab.1 * ZA p ⟨3, by decide⟩ l + ab.2 * ZB p ⟨3, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.t1 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1)) (b := (2)) m44 g.d1
    (fin8_all
      (by show (p.m1) * (0 * (2)) = (2 * p.t1 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * 0 + (2) * 0
          ring)
      (by show (p.m1) * (0 * (2 * p.m1) + (2) * (2)) = (2 * p.t1 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * 0 + (2) * (2 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1) + (2) * (2 * p.m1) + (p.t1 + 2) * (2)) = (2 * p.t1 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (1) + (2) * (p.m1 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (2) * (p.m1 * p.m1) + (p.t1 + 2) * (2 * p.m1) + (p.t1 * p.t1 + 2 * p.t1) * (2)) = (2 * p.t1 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (p.t1) + (2) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 + 2 * p.m1) + (-(p.t1)) * (2)) = (2 * p.t1 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (-(1)) + (2) * (p.m1 * p.m1 + 2 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (2) * (p.m1 * p.m1 + 2 * p.m1) + (-(p.t1)) * (2 * p.m1) + (-(p.t1 * p.t1) - 2 * p.t1) * (2)) = (2 * p.t1 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (-(p.t1)) + (2) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (2) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (p.t1 + 2) * (p.m1 * p.m1 + 2 * p.m1) + (-(p.t1)) * (p.m1 * p.m1) + (-(p.t1 * p.t1) - 2 * p.t1) * (2 * p.m1) + (-(p.t1 * p.t1 * p.t1) - 3 * p.t1 * p.t1 - 2 * p.t1) * (2)) = (2 * p.t1 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (-(p.t1 * p.t1) - p.t1) + (2) * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1) + (2) * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (p.t1 + 2) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (p.t1 * p.t1 + 2 * p.t1) * (p.m1 * p.m1 + 2 * p.m1) + (-(p.t1)) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (-(p.t1 * p.t1) - 2 * p.t1) * (p.m1 * p.m1) + (-(p.t1 * p.t1 * p.t1) - 3 * p.t1 * p.t1 - 2 * p.t1) * (2 * p.m1) + (-(p.t1 * p.t1 * p.t1 * p.t1) - 4 * p.t1 * p.t1 * p.t1 - 4 * p.t1 * p.t1) * (2)) = (2 * p.t1 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (-(p.t1 * p.t1 * p.t1) - 2 * p.t1 * p.t1) + (2) * (p.m1 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1)
          ring))

theorem pr_3_4 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨3, by decide⟩) (VV p ⟨4, by decide⟩) l = ab.1 * ZA p ⟨3, by decide⟩ l + ab.2 * ZB p ⟨4, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.t1 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2)) (b := (2)) m44 g.d2
    (fin8_all
      (by show (p.m2) * (0 * (2)) = (2 * p.t1 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * 0 + (2) * 0
          ring)
      (by show (p.m2) * (0 * (2 * p.m2) + (2) * (2)) = (2 * p.t1 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * 0 + (2) * (2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2) + (2) * (2 * p.m2) + (p.t1 + 2) * (2)) = (2 * p.t1 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (1) + (2) * (p.m2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (2) * (p.m2 * p.m2) + (p.t1 + 2) * (2 * p.m2) + (p.t1 * p.t1 + 2 * p.t1) * (2)) = (2 * p.t1 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (p.t1) + (2) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 + 2 * p.m2) + (-(p.t1)) * (2)) = (2 * p.t1 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (-(1)) + (2) * (p.m2 * p.m2 + 2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (2) * (p.m2 * p.m2 + 2 * p.m2) + (-(p.t1)) * (2 * p.m2) + (-(p.t1 * p.t1) - 2 * p.t1) * (2)) = (2 * p.t1 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (-(p.t1)) + (2) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (2) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (p.t1 + 2) * (p.m2 * p.m2 + 2 * p.m2) + (-(p.t1)) * (p.m2 * p.m2) + (-(p.t1 * p.t1) - 2 * p.t1) * (2 * p.m2) + (-(p.t1 * p.t1 * p.t1) - 3 * p.t1 * p.t1 - 2 * p.t1) * (2)) = (2 * p.t1 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (-(p.t1 * p.t1) - p.t1) + (2) * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2) + (2) * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (p.t1 + 2) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (p.t1 * p.t1 + 2 * p.t1) * (p.m2 * p.m2 + 2 * p.m2) + (-(p.t1)) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (-(p.t1 * p.t1) - 2 * p.t1) * (p.m2 * p.m2) + (-(p.t1 * p.t1 * p.t1) - 3 * p.t1 * p.t1 - 2 * p.t1) * (2 * p.m2) + (-(p.t1 * p.t1 * p.t1 * p.t1) - 4 * p.t1 * p.t1 * p.t1 - 4 * p.t1 * p.t1) * (2)) = (2 * p.t1 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (-(p.t1 * p.t1 * p.t1) - 2 * p.t1 * p.t1) + (2) * (p.m2 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2)
          ring))

theorem pr_3_5 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨3, by decide⟩) (VV p ⟨5, by decide⟩) l = ab.1 * ZA p ⟨3, by decide⟩ l + ab.2 * ZB p ⟨5, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (-(2))) m44 g.d6
    (fin8_all
      (by show (p.t1 - p.s0) * (0 * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t1 - p.s0) * (0 * 0 + (2) * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t1 - p.s0) * (0 * (1) + (2) * 0 + (p.t1 + 2) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.t1 - p.s0) * (0 * (p.s0) + (2) * (1) + (p.t1 + 2) * 0 + (p.t1 * p.t1 + 2 * p.t1) * 0) = (2) * (p.t1) + (-(2)) * (p.s0)
          ring)
      (by show (p.t1 - p.s0) * (0 * (-(1)) + (-(p.t1)) * 0) = (2) * (-(1)) + (-(2)) * (-(1))
          ring)
      (by show (p.t1 - p.s0) * (0 * (-(p.s0)) + (2) * (-(1)) + (-(p.t1)) * 0 + (-(p.t1 * p.t1) - 2 * p.t1) * 0) = (2) * (-(p.t1)) + (-(2)) * (-(p.s0))
          ring)
      (by show (p.t1 - p.s0) * (0 * (-(p.s0 * p.s0) - p.s0) + (2) * (-(p.s0)) + (p.t1 + 2) * (-(1)) + (-(p.t1)) * (1) + (-(p.t1 * p.t1) - 2 * p.t1) * 0 + (-(p.t1 * p.t1 * p.t1) - 3 * p.t1 * p.t1 - 2 * p.t1) * 0) = (2) * (-(p.t1 * p.t1) - p.t1) + (-(2)) * (-(p.s0 * p.s0) - p.s0)
          ring)
      (by show (p.t1 - p.s0) * (0 * (-(p.s0 * p.s0 * p.s0) - 2 * p.s0 * p.s0) + (2) * (-(p.s0 * p.s0) - p.s0) + (p.t1 + 2) * (-(p.s0)) + (p.t1 * p.t1 + 2 * p.t1) * (-(1)) + (-(p.t1)) * (p.s0) + (-(p.t1 * p.t1) - 2 * p.t1) * (1) + (-(p.t1 * p.t1 * p.t1) - 3 * p.t1 * p.t1 - 2 * p.t1) * 0 + (-(p.t1 * p.t1 * p.t1 * p.t1) - 4 * p.t1 * p.t1 * p.t1 - 4 * p.t1 * p.t1) * 0) = (2) * (-(p.t1 * p.t1 * p.t1) - 2 * p.t1 * p.t1) + (-(2)) * (-(p.s0 * p.s0 * p.s0) - 2 * p.s0 * p.s0)
          ring))

theorem pr_3_6 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨3, by decide⟩) (VV p ⟨6, by decide⟩) l = ab.1 * ZA p ⟨3, by decide⟩ l + ab.2 * ZB p ⟨6, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (-(2))) m44 g.d7
    (fin8_all
      (by show (p.t1 - p.s1) * (0 * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t1 - p.s1) * (0 * 0 + (2) * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t1 - p.s1) * (0 * (1) + (2) * 0 + (p.t1 + 2) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.t1 - p.s1) * (0 * (p.s1) + (2) * (1) + (p.t1 + 2) * 0 + (p.t1 * p.t1 + 2 * p.t1) * 0) = (2) * (p.t1) + (-(2)) * (p.s1)
          ring)
      (by show (p.t1 - p.s1) * (0 * (-(1)) + (-(p.t1)) * 0) = (2) * (-(1)) + (-(2)) * (-(1))
          ring)
      (by show (p.t1 - p.s1) * (0 * (-(p.s1)) + (2) * (-(1)) + (-(p.t1)) * 0 + (-(p.t1 * p.t1) - 2 * p.t1) * 0) = (2) * (-(p.t1)) + (-(2)) * (-(p.s1))
          ring)
      (by show (p.t1 - p.s1) * (0 * (-(p.s1 * p.s1) - p.s1) + (2) * (-(p.s1)) + (p.t1 + 2) * (-(1)) + (-(p.t1)) * (1) + (-(p.t1 * p.t1) - 2 * p.t1) * 0 + (-(p.t1 * p.t1 * p.t1) - 3 * p.t1 * p.t1 - 2 * p.t1) * 0) = (2) * (-(p.t1 * p.t1) - p.t1) + (-(2)) * (-(p.s1 * p.s1) - p.s1)
          ring)
      (by show (p.t1 - p.s1) * (0 * (-(p.s1 * p.s1 * p.s1) - 2 * p.s1 * p.s1) + (2) * (-(p.s1 * p.s1) - p.s1) + (p.t1 + 2) * (-(p.s1)) + (p.t1 * p.t1 + 2 * p.t1) * (-(1)) + (-(p.t1)) * (p.s1) + (-(p.t1 * p.t1) - 2 * p.t1) * (1) + (-(p.t1 * p.t1 * p.t1) - 3 * p.t1 * p.t1 - 2 * p.t1) * 0 + (-(p.t1 * p.t1 * p.t1 * p.t1) - 4 * p.t1 * p.t1 * p.t1 - 4 * p.t1 * p.t1) * 0) = (2) * (-(p.t1 * p.t1 * p.t1) - 2 * p.t1 * p.t1) + (-(2)) * (-(p.s1 * p.s1 * p.s1) - 2 * p.s1 * p.s1)
          ring))

theorem pr_3_7 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨3, by decide⟩) (VV p ⟨7, by decide⟩) l = ab.1 * ZA p ⟨3, by decide⟩ l + ab.2 * ZB p ⟨7, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (-(2))) m44 g.d8
    (fin8_all
      (by show (p.t1 - p.s2) * (0 * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t1 - p.s2) * (0 * 0 + (2) * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t1 - p.s2) * (0 * (1) + (2) * 0 + (p.t1 + 2) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.t1 - p.s2) * (0 * (p.s2) + (2) * (1) + (p.t1 + 2) * 0 + (p.t1 * p.t1 + 2 * p.t1) * 0) = (2) * (p.t1) + (-(2)) * (p.s2)
          ring)
      (by show (p.t1 - p.s2) * (0 * (-(1)) + (-(p.t1)) * 0) = (2) * (-(1)) + (-(2)) * (-(1))
          ring)
      (by show (p.t1 - p.s2) * (0 * (-(p.s2)) + (2) * (-(1)) + (-(p.t1)) * 0 + (-(p.t1 * p.t1) - 2 * p.t1) * 0) = (2) * (-(p.t1)) + (-(2)) * (-(p.s2))
          ring)
      (by show (p.t1 - p.s2) * (0 * (-(p.s2 * p.s2) - p.s2) + (2) * (-(p.s2)) + (p.t1 + 2) * (-(1)) + (-(p.t1)) * (1) + (-(p.t1 * p.t1) - 2 * p.t1) * 0 + (-(p.t1 * p.t1 * p.t1) - 3 * p.t1 * p.t1 - 2 * p.t1) * 0) = (2) * (-(p.t1 * p.t1) - p.t1) + (-(2)) * (-(p.s2 * p.s2) - p.s2)
          ring)
      (by show (p.t1 - p.s2) * (0 * (-(p.s2 * p.s2 * p.s2) - 2 * p.s2 * p.s2) + (2) * (-(p.s2 * p.s2) - p.s2) + (p.t1 + 2) * (-(p.s2)) + (p.t1 * p.t1 + 2 * p.t1) * (-(1)) + (-(p.t1)) * (p.s2) + (-(p.t1 * p.t1) - 2 * p.t1) * (1) + (-(p.t1 * p.t1 * p.t1) - 3 * p.t1 * p.t1 - 2 * p.t1) * 0 + (-(p.t1 * p.t1 * p.t1 * p.t1) - 4 * p.t1 * p.t1 * p.t1 - 4 * p.t1 * p.t1) * 0) = (2) * (-(p.t1 * p.t1 * p.t1) - 2 * p.t1 * p.t1) + (-(2)) * (-(p.s2 * p.s2 * p.s2) - 2 * p.s2 * p.s2)
          ring))

theorem pr_4_0 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨4, by decide⟩) (VV p ⟨0, by decide⟩) l = ab.1 * ZA p ⟨4, by decide⟩ l + ab.2 * ZB p ⟨0, by decide⟩ l :=
  incl_of_scaled (a := (p.t2 + 2)) (b := (2)) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * (1)) = (p.t2 + 2) * 0 + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * (1)) = (p.t2 + 2) * 0 + (2) * (1)
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t2 + 2) * (1)) = (p.t2 + 2) * (1) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t2 + 2) * 0 + (p.t2 * p.t2 + 2 * p.t2) * (1)) = (p.t2 + 2) * (p.t2) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (-(p.t2)) * (1)) = (p.t2 + 2) * (-(1)) + (2) * (1)
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (-(p.t2)) * 0 + (-(p.t2 * p.t2) - 2 * p.t2) * (1)) = (p.t2 + 2) * (-(p.t2)) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t2 + 2) * 0 + (-(p.t2)) * 0 + (-(p.t2 * p.t2) - 2 * p.t2) * 0 + (-(p.t2 * p.t2 * p.t2) - 3 * p.t2 * p.t2 - 2 * p.t2) * (1)) = (p.t2 + 2) * (-(p.t2 * p.t2) - p.t2) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t2 + 2) * 0 + (p.t2 * p.t2 + 2 * p.t2) * 0 + (-(p.t2)) * 0 + (-(p.t2 * p.t2) - 2 * p.t2) * 0 + (-(p.t2 * p.t2 * p.t2) - 3 * p.t2 * p.t2 - 2 * p.t2) * 0 + (-(p.t2 * p.t2 * p.t2 * p.t2) - 4 * p.t2 * p.t2 * p.t2 - 4 * p.t2 * p.t2) * (1)) = (p.t2 + 2) * (-(p.t2 * p.t2 * p.t2) - 2 * p.t2 * p.t2) + (2) * 0
          ring))

theorem pr_4_1 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨4, by decide⟩) (VV p ⟨1, by decide⟩) l = ab.1 * ZA p ⟨4, by decide⟩ l + ab.2 * ZB p ⟨1, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t2 + 2) * 0) = 0 * (1) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t2 + 2) * 0 + (p.t2 * p.t2 + 2 * p.t2) * 0) = 0 * (p.t2) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (-(p.t2)) * 0) = 0 * (-(1)) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (-(p.t2)) * 0 + (-(p.t2 * p.t2) - 2 * p.t2) * 0) = 0 * (-(p.t2)) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t2 + 2) * 0 + (-(p.t2)) * 0 + (-(p.t2 * p.t2) - 2 * p.t2) * 0 + (-(p.t2 * p.t2 * p.t2) - 3 * p.t2 * p.t2 - 2 * p.t2) * 0) = 0 * (-(p.t2 * p.t2) - p.t2) + 0 * 0
          ring)
      (by show (1) * (0 * (1) + (2) * 0 + (p.t2 + 2) * 0 + (p.t2 * p.t2 + 2 * p.t2) * 0 + (-(p.t2)) * 0 + (-(p.t2 * p.t2) - 2 * p.t2) * 0 + (-(p.t2 * p.t2 * p.t2) - 3 * p.t2 * p.t2 - 2 * p.t2) * 0 + (-(p.t2 * p.t2 * p.t2 * p.t2) - 4 * p.t2 * p.t2 * p.t2 - 4 * p.t2 * p.t2) * 0) = 0 * (-(p.t2 * p.t2 * p.t2) - 2 * p.t2 * p.t2) + 0 * (1)
          ring))

theorem pr_4_2 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨4, by decide⟩) (VV p ⟨2, by decide⟩) l = ab.1 * ZA p ⟨4, by decide⟩ l + ab.2 * ZB p ⟨2, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.t2 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0)) (b := (2)) m44 g.d0
    (fin8_all
      (by show (p.m0) * (0 * (2)) = (2 * p.t2 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * 0 + (2) * 0
          ring)
      (by show (p.m0) * (0 * (2 * p.m0) + (2) * (2)) = (2 * p.t2 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * 0 + (2) * (2 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0) + (2) * (2 * p.m0) + (p.t2 + 2) * (2)) = (2 * p.t2 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (1) + (2) * (p.m0 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (2) * (p.m0 * p.m0) + (p.t2 + 2) * (2 * p.m0) + (p.t2 * p.t2 + 2 * p.t2) * (2)) = (2 * p.t2 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (p.t2) + (2) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 + 2 * p.m0) + (-(p.t2)) * (2)) = (2 * p.t2 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (-(1)) + (2) * (p.m0 * p.m0 + 2 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (2) * (p.m0 * p.m0 + 2 * p.m0) + (-(p.t2)) * (2 * p.m0) + (-(p.t2 * p.t2) - 2 * p.t2) * (2)) = (2 * p.t2 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (-(p.t2)) + (2) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (2) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (p.t2 + 2) * (p.m0 * p.m0 + 2 * p.m0) + (-(p.t2)) * (p.m0 * p.m0) + (-(p.t2 * p.t2) - 2 * p.t2) * (2 * p.m0) + (-(p.t2 * p.t2 * p.t2) - 3 * p.t2 * p.t2 - 2 * p.t2) * (2)) = (2 * p.t2 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (-(p.t2 * p.t2) - p.t2) + (2) * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0) + (2) * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (p.t2 + 2) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (p.t2 * p.t2 + 2 * p.t2) * (p.m0 * p.m0 + 2 * p.m0) + (-(p.t2)) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (-(p.t2 * p.t2) - 2 * p.t2) * (p.m0 * p.m0) + (-(p.t2 * p.t2 * p.t2) - 3 * p.t2 * p.t2 - 2 * p.t2) * (2 * p.m0) + (-(p.t2 * p.t2 * p.t2 * p.t2) - 4 * p.t2 * p.t2 * p.t2 - 4 * p.t2 * p.t2) * (2)) = (2 * p.t2 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (-(p.t2 * p.t2 * p.t2) - 2 * p.t2 * p.t2) + (2) * (p.m0 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0)
          ring))

theorem pr_4_3 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨4, by decide⟩) (VV p ⟨3, by decide⟩) l = ab.1 * ZA p ⟨4, by decide⟩ l + ab.2 * ZB p ⟨3, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.t2 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1)) (b := (2)) m44 g.d1
    (fin8_all
      (by show (p.m1) * (0 * (2)) = (2 * p.t2 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * 0 + (2) * 0
          ring)
      (by show (p.m1) * (0 * (2 * p.m1) + (2) * (2)) = (2 * p.t2 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * 0 + (2) * (2 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1) + (2) * (2 * p.m1) + (p.t2 + 2) * (2)) = (2 * p.t2 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (1) + (2) * (p.m1 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (2) * (p.m1 * p.m1) + (p.t2 + 2) * (2 * p.m1) + (p.t2 * p.t2 + 2 * p.t2) * (2)) = (2 * p.t2 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (p.t2) + (2) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 + 2 * p.m1) + (-(p.t2)) * (2)) = (2 * p.t2 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (-(1)) + (2) * (p.m1 * p.m1 + 2 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (2) * (p.m1 * p.m1 + 2 * p.m1) + (-(p.t2)) * (2 * p.m1) + (-(p.t2 * p.t2) - 2 * p.t2) * (2)) = (2 * p.t2 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (-(p.t2)) + (2) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (2) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (p.t2 + 2) * (p.m1 * p.m1 + 2 * p.m1) + (-(p.t2)) * (p.m1 * p.m1) + (-(p.t2 * p.t2) - 2 * p.t2) * (2 * p.m1) + (-(p.t2 * p.t2 * p.t2) - 3 * p.t2 * p.t2 - 2 * p.t2) * (2)) = (2 * p.t2 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (-(p.t2 * p.t2) - p.t2) + (2) * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1) + (2) * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (p.t2 + 2) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (p.t2 * p.t2 + 2 * p.t2) * (p.m1 * p.m1 + 2 * p.m1) + (-(p.t2)) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (-(p.t2 * p.t2) - 2 * p.t2) * (p.m1 * p.m1) + (-(p.t2 * p.t2 * p.t2) - 3 * p.t2 * p.t2 - 2 * p.t2) * (2 * p.m1) + (-(p.t2 * p.t2 * p.t2 * p.t2) - 4 * p.t2 * p.t2 * p.t2 - 4 * p.t2 * p.t2) * (2)) = (2 * p.t2 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (-(p.t2 * p.t2 * p.t2) - 2 * p.t2 * p.t2) + (2) * (p.m1 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1)
          ring))

theorem pr_4_4 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨4, by decide⟩) (VV p ⟨4, by decide⟩) l = ab.1 * ZA p ⟨4, by decide⟩ l + ab.2 * ZB p ⟨4, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.t2 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2)) (b := (2)) m44 g.d2
    (fin8_all
      (by show (p.m2) * (0 * (2)) = (2 * p.t2 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * 0 + (2) * 0
          ring)
      (by show (p.m2) * (0 * (2 * p.m2) + (2) * (2)) = (2 * p.t2 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * 0 + (2) * (2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2) + (2) * (2 * p.m2) + (p.t2 + 2) * (2)) = (2 * p.t2 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (1) + (2) * (p.m2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (2) * (p.m2 * p.m2) + (p.t2 + 2) * (2 * p.m2) + (p.t2 * p.t2 + 2 * p.t2) * (2)) = (2 * p.t2 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (p.t2) + (2) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 + 2 * p.m2) + (-(p.t2)) * (2)) = (2 * p.t2 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (-(1)) + (2) * (p.m2 * p.m2 + 2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (2) * (p.m2 * p.m2 + 2 * p.m2) + (-(p.t2)) * (2 * p.m2) + (-(p.t2 * p.t2) - 2 * p.t2) * (2)) = (2 * p.t2 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (-(p.t2)) + (2) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (2) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (p.t2 + 2) * (p.m2 * p.m2 + 2 * p.m2) + (-(p.t2)) * (p.m2 * p.m2) + (-(p.t2 * p.t2) - 2 * p.t2) * (2 * p.m2) + (-(p.t2 * p.t2 * p.t2) - 3 * p.t2 * p.t2 - 2 * p.t2) * (2)) = (2 * p.t2 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (-(p.t2 * p.t2) - p.t2) + (2) * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2) + (2) * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (p.t2 + 2) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (p.t2 * p.t2 + 2 * p.t2) * (p.m2 * p.m2 + 2 * p.m2) + (-(p.t2)) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (-(p.t2 * p.t2) - 2 * p.t2) * (p.m2 * p.m2) + (-(p.t2 * p.t2 * p.t2) - 3 * p.t2 * p.t2 - 2 * p.t2) * (2 * p.m2) + (-(p.t2 * p.t2 * p.t2 * p.t2) - 4 * p.t2 * p.t2 * p.t2 - 4 * p.t2 * p.t2) * (2)) = (2 * p.t2 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (-(p.t2 * p.t2 * p.t2) - 2 * p.t2 * p.t2) + (2) * (p.m2 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2)
          ring))

theorem pr_4_5 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨4, by decide⟩) (VV p ⟨5, by decide⟩) l = ab.1 * ZA p ⟨4, by decide⟩ l + ab.2 * ZB p ⟨5, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (-(2))) m44 g.d9
    (fin8_all
      (by show (p.t2 - p.s0) * (0 * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t2 - p.s0) * (0 * 0 + (2) * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t2 - p.s0) * (0 * (1) + (2) * 0 + (p.t2 + 2) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.t2 - p.s0) * (0 * (p.s0) + (2) * (1) + (p.t2 + 2) * 0 + (p.t2 * p.t2 + 2 * p.t2) * 0) = (2) * (p.t2) + (-(2)) * (p.s0)
          ring)
      (by show (p.t2 - p.s0) * (0 * (-(1)) + (-(p.t2)) * 0) = (2) * (-(1)) + (-(2)) * (-(1))
          ring)
      (by show (p.t2 - p.s0) * (0 * (-(p.s0)) + (2) * (-(1)) + (-(p.t2)) * 0 + (-(p.t2 * p.t2) - 2 * p.t2) * 0) = (2) * (-(p.t2)) + (-(2)) * (-(p.s0))
          ring)
      (by show (p.t2 - p.s0) * (0 * (-(p.s0 * p.s0) - p.s0) + (2) * (-(p.s0)) + (p.t2 + 2) * (-(1)) + (-(p.t2)) * (1) + (-(p.t2 * p.t2) - 2 * p.t2) * 0 + (-(p.t2 * p.t2 * p.t2) - 3 * p.t2 * p.t2 - 2 * p.t2) * 0) = (2) * (-(p.t2 * p.t2) - p.t2) + (-(2)) * (-(p.s0 * p.s0) - p.s0)
          ring)
      (by show (p.t2 - p.s0) * (0 * (-(p.s0 * p.s0 * p.s0) - 2 * p.s0 * p.s0) + (2) * (-(p.s0 * p.s0) - p.s0) + (p.t2 + 2) * (-(p.s0)) + (p.t2 * p.t2 + 2 * p.t2) * (-(1)) + (-(p.t2)) * (p.s0) + (-(p.t2 * p.t2) - 2 * p.t2) * (1) + (-(p.t2 * p.t2 * p.t2) - 3 * p.t2 * p.t2 - 2 * p.t2) * 0 + (-(p.t2 * p.t2 * p.t2 * p.t2) - 4 * p.t2 * p.t2 * p.t2 - 4 * p.t2 * p.t2) * 0) = (2) * (-(p.t2 * p.t2 * p.t2) - 2 * p.t2 * p.t2) + (-(2)) * (-(p.s0 * p.s0 * p.s0) - 2 * p.s0 * p.s0)
          ring))

theorem pr_4_6 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨4, by decide⟩) (VV p ⟨6, by decide⟩) l = ab.1 * ZA p ⟨4, by decide⟩ l + ab.2 * ZB p ⟨6, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (-(2))) m44 g.d10
    (fin8_all
      (by show (p.t2 - p.s1) * (0 * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t2 - p.s1) * (0 * 0 + (2) * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t2 - p.s1) * (0 * (1) + (2) * 0 + (p.t2 + 2) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.t2 - p.s1) * (0 * (p.s1) + (2) * (1) + (p.t2 + 2) * 0 + (p.t2 * p.t2 + 2 * p.t2) * 0) = (2) * (p.t2) + (-(2)) * (p.s1)
          ring)
      (by show (p.t2 - p.s1) * (0 * (-(1)) + (-(p.t2)) * 0) = (2) * (-(1)) + (-(2)) * (-(1))
          ring)
      (by show (p.t2 - p.s1) * (0 * (-(p.s1)) + (2) * (-(1)) + (-(p.t2)) * 0 + (-(p.t2 * p.t2) - 2 * p.t2) * 0) = (2) * (-(p.t2)) + (-(2)) * (-(p.s1))
          ring)
      (by show (p.t2 - p.s1) * (0 * (-(p.s1 * p.s1) - p.s1) + (2) * (-(p.s1)) + (p.t2 + 2) * (-(1)) + (-(p.t2)) * (1) + (-(p.t2 * p.t2) - 2 * p.t2) * 0 + (-(p.t2 * p.t2 * p.t2) - 3 * p.t2 * p.t2 - 2 * p.t2) * 0) = (2) * (-(p.t2 * p.t2) - p.t2) + (-(2)) * (-(p.s1 * p.s1) - p.s1)
          ring)
      (by show (p.t2 - p.s1) * (0 * (-(p.s1 * p.s1 * p.s1) - 2 * p.s1 * p.s1) + (2) * (-(p.s1 * p.s1) - p.s1) + (p.t2 + 2) * (-(p.s1)) + (p.t2 * p.t2 + 2 * p.t2) * (-(1)) + (-(p.t2)) * (p.s1) + (-(p.t2 * p.t2) - 2 * p.t2) * (1) + (-(p.t2 * p.t2 * p.t2) - 3 * p.t2 * p.t2 - 2 * p.t2) * 0 + (-(p.t2 * p.t2 * p.t2 * p.t2) - 4 * p.t2 * p.t2 * p.t2 - 4 * p.t2 * p.t2) * 0) = (2) * (-(p.t2 * p.t2 * p.t2) - 2 * p.t2 * p.t2) + (-(2)) * (-(p.s1 * p.s1 * p.s1) - 2 * p.s1 * p.s1)
          ring))

theorem pr_4_7 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨4, by decide⟩) (VV p ⟨7, by decide⟩) l = ab.1 * ZA p ⟨4, by decide⟩ l + ab.2 * ZB p ⟨7, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (-(2))) m44 g.d11
    (fin8_all
      (by show (p.t2 - p.s2) * (0 * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t2 - p.s2) * (0 * 0 + (2) * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t2 - p.s2) * (0 * (1) + (2) * 0 + (p.t2 + 2) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.t2 - p.s2) * (0 * (p.s2) + (2) * (1) + (p.t2 + 2) * 0 + (p.t2 * p.t2 + 2 * p.t2) * 0) = (2) * (p.t2) + (-(2)) * (p.s2)
          ring)
      (by show (p.t2 - p.s2) * (0 * (-(1)) + (-(p.t2)) * 0) = (2) * (-(1)) + (-(2)) * (-(1))
          ring)
      (by show (p.t2 - p.s2) * (0 * (-(p.s2)) + (2) * (-(1)) + (-(p.t2)) * 0 + (-(p.t2 * p.t2) - 2 * p.t2) * 0) = (2) * (-(p.t2)) + (-(2)) * (-(p.s2))
          ring)
      (by show (p.t2 - p.s2) * (0 * (-(p.s2 * p.s2) - p.s2) + (2) * (-(p.s2)) + (p.t2 + 2) * (-(1)) + (-(p.t2)) * (1) + (-(p.t2 * p.t2) - 2 * p.t2) * 0 + (-(p.t2 * p.t2 * p.t2) - 3 * p.t2 * p.t2 - 2 * p.t2) * 0) = (2) * (-(p.t2 * p.t2) - p.t2) + (-(2)) * (-(p.s2 * p.s2) - p.s2)
          ring)
      (by show (p.t2 - p.s2) * (0 * (-(p.s2 * p.s2 * p.s2) - 2 * p.s2 * p.s2) + (2) * (-(p.s2 * p.s2) - p.s2) + (p.t2 + 2) * (-(p.s2)) + (p.t2 * p.t2 + 2 * p.t2) * (-(1)) + (-(p.t2)) * (p.s2) + (-(p.t2 * p.t2) - 2 * p.t2) * (1) + (-(p.t2 * p.t2 * p.t2) - 3 * p.t2 * p.t2 - 2 * p.t2) * 0 + (-(p.t2 * p.t2 * p.t2 * p.t2) - 4 * p.t2 * p.t2 * p.t2 - 4 * p.t2 * p.t2) * 0) = (2) * (-(p.t2 * p.t2 * p.t2) - 2 * p.t2 * p.t2) + (-(2)) * (-(p.s2 * p.s2 * p.s2) - 2 * p.s2 * p.s2)
          ring))

theorem pr_5_0 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨5, by decide⟩) (VV p ⟨0, by decide⟩) l = ab.1 * ZA p ⟨5, by decide⟩ l + ab.2 * ZB p ⟨0, by decide⟩ l :=
  incl_of_scaled (a := (p.t3 + 2)) (b := (2)) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * (1)) = (p.t3 + 2) * 0 + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * (1)) = (p.t3 + 2) * 0 + (2) * (1)
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t3 + 2) * (1)) = (p.t3 + 2) * (1) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t3 + 2) * 0 + (p.t3 * p.t3 + 2 * p.t3) * (1)) = (p.t3 + 2) * (p.t3) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (-(p.t3)) * (1)) = (p.t3 + 2) * (-(1)) + (2) * (1)
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (-(p.t3)) * 0 + (-(p.t3 * p.t3) - 2 * p.t3) * (1)) = (p.t3 + 2) * (-(p.t3)) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t3 + 2) * 0 + (-(p.t3)) * 0 + (-(p.t3 * p.t3) - 2 * p.t3) * 0 + (-(p.t3 * p.t3 * p.t3) - 3 * p.t3 * p.t3 - 2 * p.t3) * (1)) = (p.t3 + 2) * (-(p.t3 * p.t3) - p.t3) + (2) * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t3 + 2) * 0 + (p.t3 * p.t3 + 2 * p.t3) * 0 + (-(p.t3)) * 0 + (-(p.t3 * p.t3) - 2 * p.t3) * 0 + (-(p.t3 * p.t3 * p.t3) - 3 * p.t3 * p.t3 - 2 * p.t3) * 0 + (-(p.t3 * p.t3 * p.t3 * p.t3) - 4 * p.t3 * p.t3 * p.t3 - 4 * p.t3 * p.t3) * (1)) = (p.t3 + 2) * (-(p.t3 * p.t3 * p.t3) - 2 * p.t3 * p.t3) + (2) * 0
          ring))

theorem pr_5_1 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨5, by decide⟩) (VV p ⟨1, by decide⟩) l = ab.1 * ZA p ⟨5, by decide⟩ l + ab.2 * ZB p ⟨1, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t3 + 2) * 0) = 0 * (1) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t3 + 2) * 0 + (p.t3 * p.t3 + 2 * p.t3) * 0) = 0 * (p.t3) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (-(p.t3)) * 0) = 0 * (-(1)) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (-(p.t3)) * 0 + (-(p.t3 * p.t3) - 2 * p.t3) * 0) = 0 * (-(p.t3)) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (2) * 0 + (p.t3 + 2) * 0 + (-(p.t3)) * 0 + (-(p.t3 * p.t3) - 2 * p.t3) * 0 + (-(p.t3 * p.t3 * p.t3) - 3 * p.t3 * p.t3 - 2 * p.t3) * 0) = 0 * (-(p.t3 * p.t3) - p.t3) + 0 * 0
          ring)
      (by show (1) * (0 * (1) + (2) * 0 + (p.t3 + 2) * 0 + (p.t3 * p.t3 + 2 * p.t3) * 0 + (-(p.t3)) * 0 + (-(p.t3 * p.t3) - 2 * p.t3) * 0 + (-(p.t3 * p.t3 * p.t3) - 3 * p.t3 * p.t3 - 2 * p.t3) * 0 + (-(p.t3 * p.t3 * p.t3 * p.t3) - 4 * p.t3 * p.t3 * p.t3 - 4 * p.t3 * p.t3) * 0) = 0 * (-(p.t3 * p.t3 * p.t3) - 2 * p.t3 * p.t3) + 0 * (1)
          ring))

theorem pr_5_2 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨5, by decide⟩) (VV p ⟨2, by decide⟩) l = ab.1 * ZA p ⟨5, by decide⟩ l + ab.2 * ZB p ⟨2, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.t3 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0)) (b := (2)) m44 g.d0
    (fin8_all
      (by show (p.m0) * (0 * (2)) = (2 * p.t3 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * 0 + (2) * 0
          ring)
      (by show (p.m0) * (0 * (2 * p.m0) + (2) * (2)) = (2 * p.t3 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * 0 + (2) * (2 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0) + (2) * (2 * p.m0) + (p.t3 + 2) * (2)) = (2 * p.t3 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (1) + (2) * (p.m0 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (2) * (p.m0 * p.m0) + (p.t3 + 2) * (2 * p.m0) + (p.t3 * p.t3 + 2 * p.t3) * (2)) = (2 * p.t3 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (p.t3) + (2) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 + 2 * p.m0) + (-(p.t3)) * (2)) = (2 * p.t3 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (-(1)) + (2) * (p.m0 * p.m0 + 2 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (2) * (p.m0 * p.m0 + 2 * p.m0) + (-(p.t3)) * (2 * p.m0) + (-(p.t3 * p.t3) - 2 * p.t3) * (2)) = (2 * p.t3 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (-(p.t3)) + (2) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (2) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (p.t3 + 2) * (p.m0 * p.m0 + 2 * p.m0) + (-(p.t3)) * (p.m0 * p.m0) + (-(p.t3 * p.t3) - 2 * p.t3) * (2 * p.m0) + (-(p.t3 * p.t3 * p.t3) - 3 * p.t3 * p.t3 - 2 * p.t3) * (2)) = (2 * p.t3 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (-(p.t3 * p.t3) - p.t3) + (2) * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (p.m0) * (0 * (p.m0 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0) + (2) * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (p.t3 + 2) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (p.t3 * p.t3 + 2 * p.t3) * (p.m0 * p.m0 + 2 * p.m0) + (-(p.t3)) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (-(p.t3 * p.t3) - 2 * p.t3) * (p.m0 * p.m0) + (-(p.t3 * p.t3 * p.t3) - 3 * p.t3 * p.t3 - 2 * p.t3) * (2 * p.m0) + (-(p.t3 * p.t3 * p.t3 * p.t3) - 4 * p.t3 * p.t3 * p.t3 - 4 * p.t3 * p.t3) * (2)) = (2 * p.t3 * p.m0 + 2 * p.m0 * p.m0 + 4 * p.m0) * (-(p.t3 * p.t3 * p.t3) - 2 * p.t3 * p.t3) + (2) * (p.m0 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0)
          ring))

theorem pr_5_3 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨5, by decide⟩) (VV p ⟨3, by decide⟩) l = ab.1 * ZA p ⟨5, by decide⟩ l + ab.2 * ZB p ⟨3, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.t3 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1)) (b := (2)) m44 g.d1
    (fin8_all
      (by show (p.m1) * (0 * (2)) = (2 * p.t3 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * 0 + (2) * 0
          ring)
      (by show (p.m1) * (0 * (2 * p.m1) + (2) * (2)) = (2 * p.t3 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * 0 + (2) * (2 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1) + (2) * (2 * p.m1) + (p.t3 + 2) * (2)) = (2 * p.t3 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (1) + (2) * (p.m1 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (2) * (p.m1 * p.m1) + (p.t3 + 2) * (2 * p.m1) + (p.t3 * p.t3 + 2 * p.t3) * (2)) = (2 * p.t3 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (p.t3) + (2) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 + 2 * p.m1) + (-(p.t3)) * (2)) = (2 * p.t3 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (-(1)) + (2) * (p.m1 * p.m1 + 2 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (2) * (p.m1 * p.m1 + 2 * p.m1) + (-(p.t3)) * (2 * p.m1) + (-(p.t3 * p.t3) - 2 * p.t3) * (2)) = (2 * p.t3 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (-(p.t3)) + (2) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (2) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (p.t3 + 2) * (p.m1 * p.m1 + 2 * p.m1) + (-(p.t3)) * (p.m1 * p.m1) + (-(p.t3 * p.t3) - 2 * p.t3) * (2 * p.m1) + (-(p.t3 * p.t3 * p.t3) - 3 * p.t3 * p.t3 - 2 * p.t3) * (2)) = (2 * p.t3 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (-(p.t3 * p.t3) - p.t3) + (2) * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (p.m1) * (0 * (p.m1 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1) + (2) * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (p.t3 + 2) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (p.t3 * p.t3 + 2 * p.t3) * (p.m1 * p.m1 + 2 * p.m1) + (-(p.t3)) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (-(p.t3 * p.t3) - 2 * p.t3) * (p.m1 * p.m1) + (-(p.t3 * p.t3 * p.t3) - 3 * p.t3 * p.t3 - 2 * p.t3) * (2 * p.m1) + (-(p.t3 * p.t3 * p.t3 * p.t3) - 4 * p.t3 * p.t3 * p.t3 - 4 * p.t3 * p.t3) * (2)) = (2 * p.t3 * p.m1 + 2 * p.m1 * p.m1 + 4 * p.m1) * (-(p.t3 * p.t3 * p.t3) - 2 * p.t3 * p.t3) + (2) * (p.m1 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1)
          ring))

theorem pr_5_4 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨5, by decide⟩) (VV p ⟨4, by decide⟩) l = ab.1 * ZA p ⟨5, by decide⟩ l + ab.2 * ZB p ⟨4, by decide⟩ l :=
  incl_of_scaled (a := (2 * p.t3 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2)) (b := (2)) m44 g.d2
    (fin8_all
      (by show (p.m2) * (0 * (2)) = (2 * p.t3 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * 0 + (2) * 0
          ring)
      (by show (p.m2) * (0 * (2 * p.m2) + (2) * (2)) = (2 * p.t3 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * 0 + (2) * (2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2) + (2) * (2 * p.m2) + (p.t3 + 2) * (2)) = (2 * p.t3 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (1) + (2) * (p.m2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (2) * (p.m2 * p.m2) + (p.t3 + 2) * (2 * p.m2) + (p.t3 * p.t3 + 2 * p.t3) * (2)) = (2 * p.t3 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (p.t3) + (2) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 + 2 * p.m2) + (-(p.t3)) * (2)) = (2 * p.t3 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (-(1)) + (2) * (p.m2 * p.m2 + 2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (2) * (p.m2 * p.m2 + 2 * p.m2) + (-(p.t3)) * (2 * p.m2) + (-(p.t3 * p.t3) - 2 * p.t3) * (2)) = (2 * p.t3 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (-(p.t3)) + (2) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (2) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (p.t3 + 2) * (p.m2 * p.m2 + 2 * p.m2) + (-(p.t3)) * (p.m2 * p.m2) + (-(p.t3 * p.t3) - 2 * p.t3) * (2 * p.m2) + (-(p.t3 * p.t3 * p.t3) - 3 * p.t3 * p.t3 - 2 * p.t3) * (2)) = (2 * p.t3 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (-(p.t3 * p.t3) - p.t3) + (2) * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (p.m2) * (0 * (p.m2 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2) + (2) * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (p.t3 + 2) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (p.t3 * p.t3 + 2 * p.t3) * (p.m2 * p.m2 + 2 * p.m2) + (-(p.t3)) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (-(p.t3 * p.t3) - 2 * p.t3) * (p.m2 * p.m2) + (-(p.t3 * p.t3 * p.t3) - 3 * p.t3 * p.t3 - 2 * p.t3) * (2 * p.m2) + (-(p.t3 * p.t3 * p.t3 * p.t3) - 4 * p.t3 * p.t3 * p.t3 - 4 * p.t3 * p.t3) * (2)) = (2 * p.t3 * p.m2 + 2 * p.m2 * p.m2 + 4 * p.m2) * (-(p.t3 * p.t3 * p.t3) - 2 * p.t3 * p.t3) + (2) * (p.m2 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2)
          ring))

theorem pr_5_5 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨5, by decide⟩) (VV p ⟨5, by decide⟩) l = ab.1 * ZA p ⟨5, by decide⟩ l + ab.2 * ZB p ⟨5, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (-(2))) m44 g.d12
    (fin8_all
      (by show (p.t3 - p.s0) * (0 * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t3 - p.s0) * (0 * 0 + (2) * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t3 - p.s0) * (0 * (1) + (2) * 0 + (p.t3 + 2) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.t3 - p.s0) * (0 * (p.s0) + (2) * (1) + (p.t3 + 2) * 0 + (p.t3 * p.t3 + 2 * p.t3) * 0) = (2) * (p.t3) + (-(2)) * (p.s0)
          ring)
      (by show (p.t3 - p.s0) * (0 * (-(1)) + (-(p.t3)) * 0) = (2) * (-(1)) + (-(2)) * (-(1))
          ring)
      (by show (p.t3 - p.s0) * (0 * (-(p.s0)) + (2) * (-(1)) + (-(p.t3)) * 0 + (-(p.t3 * p.t3) - 2 * p.t3) * 0) = (2) * (-(p.t3)) + (-(2)) * (-(p.s0))
          ring)
      (by show (p.t3 - p.s0) * (0 * (-(p.s0 * p.s0) - p.s0) + (2) * (-(p.s0)) + (p.t3 + 2) * (-(1)) + (-(p.t3)) * (1) + (-(p.t3 * p.t3) - 2 * p.t3) * 0 + (-(p.t3 * p.t3 * p.t3) - 3 * p.t3 * p.t3 - 2 * p.t3) * 0) = (2) * (-(p.t3 * p.t3) - p.t3) + (-(2)) * (-(p.s0 * p.s0) - p.s0)
          ring)
      (by show (p.t3 - p.s0) * (0 * (-(p.s0 * p.s0 * p.s0) - 2 * p.s0 * p.s0) + (2) * (-(p.s0 * p.s0) - p.s0) + (p.t3 + 2) * (-(p.s0)) + (p.t3 * p.t3 + 2 * p.t3) * (-(1)) + (-(p.t3)) * (p.s0) + (-(p.t3 * p.t3) - 2 * p.t3) * (1) + (-(p.t3 * p.t3 * p.t3) - 3 * p.t3 * p.t3 - 2 * p.t3) * 0 + (-(p.t3 * p.t3 * p.t3 * p.t3) - 4 * p.t3 * p.t3 * p.t3 - 4 * p.t3 * p.t3) * 0) = (2) * (-(p.t3 * p.t3 * p.t3) - 2 * p.t3 * p.t3) + (-(2)) * (-(p.s0 * p.s0 * p.s0) - 2 * p.s0 * p.s0)
          ring))

theorem pr_5_6 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨5, by decide⟩) (VV p ⟨6, by decide⟩) l = ab.1 * ZA p ⟨5, by decide⟩ l + ab.2 * ZB p ⟨6, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (-(2))) m44 g.d13
    (fin8_all
      (by show (p.t3 - p.s1) * (0 * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t3 - p.s1) * (0 * 0 + (2) * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t3 - p.s1) * (0 * (1) + (2) * 0 + (p.t3 + 2) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.t3 - p.s1) * (0 * (p.s1) + (2) * (1) + (p.t3 + 2) * 0 + (p.t3 * p.t3 + 2 * p.t3) * 0) = (2) * (p.t3) + (-(2)) * (p.s1)
          ring)
      (by show (p.t3 - p.s1) * (0 * (-(1)) + (-(p.t3)) * 0) = (2) * (-(1)) + (-(2)) * (-(1))
          ring)
      (by show (p.t3 - p.s1) * (0 * (-(p.s1)) + (2) * (-(1)) + (-(p.t3)) * 0 + (-(p.t3 * p.t3) - 2 * p.t3) * 0) = (2) * (-(p.t3)) + (-(2)) * (-(p.s1))
          ring)
      (by show (p.t3 - p.s1) * (0 * (-(p.s1 * p.s1) - p.s1) + (2) * (-(p.s1)) + (p.t3 + 2) * (-(1)) + (-(p.t3)) * (1) + (-(p.t3 * p.t3) - 2 * p.t3) * 0 + (-(p.t3 * p.t3 * p.t3) - 3 * p.t3 * p.t3 - 2 * p.t3) * 0) = (2) * (-(p.t3 * p.t3) - p.t3) + (-(2)) * (-(p.s1 * p.s1) - p.s1)
          ring)
      (by show (p.t3 - p.s1) * (0 * (-(p.s1 * p.s1 * p.s1) - 2 * p.s1 * p.s1) + (2) * (-(p.s1 * p.s1) - p.s1) + (p.t3 + 2) * (-(p.s1)) + (p.t3 * p.t3 + 2 * p.t3) * (-(1)) + (-(p.t3)) * (p.s1) + (-(p.t3 * p.t3) - 2 * p.t3) * (1) + (-(p.t3 * p.t3 * p.t3) - 3 * p.t3 * p.t3 - 2 * p.t3) * 0 + (-(p.t3 * p.t3 * p.t3 * p.t3) - 4 * p.t3 * p.t3 * p.t3 - 4 * p.t3 * p.t3) * 0) = (2) * (-(p.t3 * p.t3 * p.t3) - 2 * p.t3 * p.t3) + (-(2)) * (-(p.s1 * p.s1 * p.s1) - 2 * p.s1 * p.s1)
          ring))

theorem pr_5_7 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨5, by decide⟩) (VV p ⟨7, by decide⟩) l = ab.1 * ZA p ⟨5, by decide⟩ l + ab.2 * ZB p ⟨7, by decide⟩ l :=
  incl_of_scaled (a := (2)) (b := (-(2))) m44 g.d14
    (fin8_all
      (by show (p.t3 - p.s2) * (0 * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t3 - p.s2) * (0 * 0 + (2) * 0) = (2) * 0 + (-(2)) * 0
          ring)
      (by show (p.t3 - p.s2) * (0 * (1) + (2) * 0 + (p.t3 + 2) * 0) = (2) * (1) + (-(2)) * (1)
          ring)
      (by show (p.t3 - p.s2) * (0 * (p.s2) + (2) * (1) + (p.t3 + 2) * 0 + (p.t3 * p.t3 + 2 * p.t3) * 0) = (2) * (p.t3) + (-(2)) * (p.s2)
          ring)
      (by show (p.t3 - p.s2) * (0 * (-(1)) + (-(p.t3)) * 0) = (2) * (-(1)) + (-(2)) * (-(1))
          ring)
      (by show (p.t3 - p.s2) * (0 * (-(p.s2)) + (2) * (-(1)) + (-(p.t3)) * 0 + (-(p.t3 * p.t3) - 2 * p.t3) * 0) = (2) * (-(p.t3)) + (-(2)) * (-(p.s2))
          ring)
      (by show (p.t3 - p.s2) * (0 * (-(p.s2 * p.s2) - p.s2) + (2) * (-(p.s2)) + (p.t3 + 2) * (-(1)) + (-(p.t3)) * (1) + (-(p.t3 * p.t3) - 2 * p.t3) * 0 + (-(p.t3 * p.t3 * p.t3) - 3 * p.t3 * p.t3 - 2 * p.t3) * 0) = (2) * (-(p.t3 * p.t3) - p.t3) + (-(2)) * (-(p.s2 * p.s2) - p.s2)
          ring)
      (by show (p.t3 - p.s2) * (0 * (-(p.s2 * p.s2 * p.s2) - 2 * p.s2 * p.s2) + (2) * (-(p.s2 * p.s2) - p.s2) + (p.t3 + 2) * (-(p.s2)) + (p.t3 * p.t3 + 2 * p.t3) * (-(1)) + (-(p.t3)) * (p.s2) + (-(p.t3 * p.t3) - 2 * p.t3) * (1) + (-(p.t3 * p.t3 * p.t3) - 3 * p.t3 * p.t3 - 2 * p.t3) * 0 + (-(p.t3 * p.t3 * p.t3 * p.t3) - 4 * p.t3 * p.t3 * p.t3 - 4 * p.t3 * p.t3) * 0) = (2) * (-(p.t3 * p.t3 * p.t3) - 2 * p.t3 * p.t3) + (-(2)) * (-(p.s2 * p.s2 * p.s2) - 2 * p.s2 * p.s2)
          ring))

theorem pr_6_0 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨6, by decide⟩) (VV p ⟨0, by decide⟩) l = ab.1 * ZA p ⟨6, by decide⟩ l + ab.2 * ZB p ⟨0, by decide⟩ l :=
  incl_of_scaled (a := (1)) (b := (-(2))) m44 g.d15
    (fin8_all
      (by show (p.r0 - 2) * (0 * (1)) = (1) * 0 + (-(2)) * 0
          ring)
      (by show (p.r0 - 2) * (0 * 0 + 0 * (1)) = (1) * (2) + (-(2)) * (1)
          ring)
      (by show (p.r0 - 2) * (0 * 0 + 0 * 0 + (1) * (1)) = (1) * (p.r0 - 2) + (-(2)) * 0
          ring)
      (by show (p.r0 - 2) * (0 * 0 + 0 * 0 + (1) * 0 + (p.r0) * (1)) = (1) * (p.r0 * p.r0 - 2 * p.r0) + (-(2)) * 0
          ring)
      (by show (p.r0 - 2) * (0 * 0 + (1) * (1)) = (1) * (p.r0) + (-(2)) * (1)
          ring)
      (by show (p.r0 - 2) * (0 * 0 + 0 * 0 + (1) * 0 + (p.r0) * (1)) = (1) * (p.r0 * p.r0 - 2 * p.r0) + (-(2)) * 0
          ring)
      (by show (p.r0 - 2) * (0 * 0 + 0 * 0 + (1) * 0 + (1) * 0 + (p.r0) * 0 + (p.r0 * p.r0 - p.r0) * (1)) = (1) * (p.r0 * p.r0 * p.r0 - 3 * p.r0 * p.r0 + 2 * p.r0) + (-(2)) * 0
          ring)
      (by show (p.r0 - 2) * (0 * 0 + 0 * 0 + (1) * 0 + (p.r0) * 0 + (1) * 0 + (p.r0) * 0 + (p.r0 * p.r0 - p.r0) * 0 + (p.r0 * p.r0 * p.r0 - 2 * p.r0 * p.r0) * (1)) = (1) * (p.r0 * p.r0 * p.r0 * p.r0 - 4 * p.r0 * p.r0 * p.r0 + 4 * p.r0 * p.r0) + (-(2)) * 0
          ring))

theorem pr_6_1 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨6, by decide⟩) (VV p ⟨1, by decide⟩) l = ab.1 * ZA p ⟨6, by decide⟩ l + ab.2 * ZB p ⟨1, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0) = 0 * (2) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + (1) * 0) = 0 * (p.r0 - 2) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + (1) * 0 + (p.r0) * 0) = 0 * (p.r0 * p.r0 - 2 * p.r0) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (1) * 0) = 0 * (p.r0) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + (1) * 0 + (p.r0) * 0) = 0 * (p.r0 * p.r0 - 2 * p.r0) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + (1) * 0 + (1) * 0 + (p.r0) * 0 + (p.r0 * p.r0 - p.r0) * 0) = 0 * (p.r0 * p.r0 * p.r0 - 3 * p.r0 * p.r0 + 2 * p.r0) + 0 * 0
          ring)
      (by show (1) * (0 * (1) + 0 * 0 + (1) * 0 + (p.r0) * 0 + (1) * 0 + (p.r0) * 0 + (p.r0 * p.r0 - p.r0) * 0 + (p.r0 * p.r0 * p.r0 - 2 * p.r0 * p.r0) * 0) = 0 * (p.r0 * p.r0 * p.r0 * p.r0 - 4 * p.r0 * p.r0 * p.r0 + 4 * p.r0 * p.r0) + 0 * (1)
          ring))

theorem pr_6_2 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨6, by decide⟩) (VV p ⟨2, by decide⟩) l = ab.1 * ZA p ⟨6, by decide⟩ l + ab.2 * ZB p ⟨2, by decide⟩ l :=
  incl_of_scaled (a := (-(2 * p.m0))) (b := (2)) m44 g.d16
    (fin8_all
      (by show (-(p.r0 * p.m0) + p.m0 * p.m0 + 2 * p.m0) * (0 * (2)) = (-(2 * p.m0)) * 0 + (2) * 0
          ring)
      (by show (-(p.r0 * p.m0) + p.m0 * p.m0 + 2 * p.m0) * (0 * (2 * p.m0) + 0 * (2)) = (-(2 * p.m0)) * (2) + (2) * (2 * p.m0)
          ring)
      (by show (-(p.r0 * p.m0) + p.m0 * p.m0 + 2 * p.m0) * (0 * (p.m0 * p.m0) + 0 * (2 * p.m0) + (1) * (2)) = (-(2 * p.m0)) * (p.r0 - 2) + (2) * (p.m0 * p.m0)
          ring)
      (by show (-(p.r0 * p.m0) + p.m0 * p.m0 + 2 * p.m0) * (0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + 0 * (p.m0 * p.m0) + (1) * (2 * p.m0) + (p.r0) * (2)) = (-(2 * p.m0)) * (p.r0 * p.r0 - 2 * p.r0) + (2) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (-(p.r0 * p.m0) + p.m0 * p.m0 + 2 * p.m0) * (0 * (p.m0 * p.m0 + 2 * p.m0) + (1) * (2)) = (-(2 * p.m0)) * (p.r0) + (2) * (p.m0 * p.m0 + 2 * p.m0)
          ring)
      (by show (-(p.r0 * p.m0) + p.m0 * p.m0 + 2 * p.m0) * (0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + 0 * (p.m0 * p.m0 + 2 * p.m0) + (1) * (2 * p.m0) + (p.r0) * (2)) = (-(2 * p.m0)) * (p.r0 * p.r0 - 2 * p.r0) + (2) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (-(p.r0 * p.m0) + p.m0 * p.m0 + 2 * p.m0) * (0 * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + 0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (1) * (p.m0 * p.m0 + 2 * p.m0) + (1) * (p.m0 * p.m0) + (p.r0) * (2 * p.m0) + (p.r0 * p.r0 - p.r0) * (2)) = (-(2 * p.m0)) * (p.r0 * p.r0 * p.r0 - 3 * p.r0 * p.r0 + 2 * p.r0) + (2) * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (-(p.r0 * p.m0) + p.m0 * p.m0 + 2 * p.m0) * (0 * (p.m0 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0) + 0 * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (1) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (p.r0) * (p.m0 * p.m0 + 2 * p.m0) + (1) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (p.r0) * (p.m0 * p.m0) + (p.r0 * p.r0 - p.r0) * (2 * p.m0) + (p.r0 * p.r0 * p.r0 - 2 * p.r0 * p.r0) * (2)) = (-(2 * p.m0)) * (p.r0 * p.r0 * p.r0 * p.r0 - 4 * p.r0 * p.r0 * p.r0 + 4 * p.r0 * p.r0) + (2) * (p.m0 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0)
          ring))

theorem pr_6_3 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨6, by decide⟩) (VV p ⟨3, by decide⟩) l = ab.1 * ZA p ⟨6, by decide⟩ l + ab.2 * ZB p ⟨3, by decide⟩ l :=
  incl_of_scaled (a := (-(2 * p.m1))) (b := (2)) m44 g.d17
    (fin8_all
      (by show (-(p.r0 * p.m1) + p.m1 * p.m1 + 2 * p.m1) * (0 * (2)) = (-(2 * p.m1)) * 0 + (2) * 0
          ring)
      (by show (-(p.r0 * p.m1) + p.m1 * p.m1 + 2 * p.m1) * (0 * (2 * p.m1) + 0 * (2)) = (-(2 * p.m1)) * (2) + (2) * (2 * p.m1)
          ring)
      (by show (-(p.r0 * p.m1) + p.m1 * p.m1 + 2 * p.m1) * (0 * (p.m1 * p.m1) + 0 * (2 * p.m1) + (1) * (2)) = (-(2 * p.m1)) * (p.r0 - 2) + (2) * (p.m1 * p.m1)
          ring)
      (by show (-(p.r0 * p.m1) + p.m1 * p.m1 + 2 * p.m1) * (0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + 0 * (p.m1 * p.m1) + (1) * (2 * p.m1) + (p.r0) * (2)) = (-(2 * p.m1)) * (p.r0 * p.r0 - 2 * p.r0) + (2) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (-(p.r0 * p.m1) + p.m1 * p.m1 + 2 * p.m1) * (0 * (p.m1 * p.m1 + 2 * p.m1) + (1) * (2)) = (-(2 * p.m1)) * (p.r0) + (2) * (p.m1 * p.m1 + 2 * p.m1)
          ring)
      (by show (-(p.r0 * p.m1) + p.m1 * p.m1 + 2 * p.m1) * (0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + 0 * (p.m1 * p.m1 + 2 * p.m1) + (1) * (2 * p.m1) + (p.r0) * (2)) = (-(2 * p.m1)) * (p.r0 * p.r0 - 2 * p.r0) + (2) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (-(p.r0 * p.m1) + p.m1 * p.m1 + 2 * p.m1) * (0 * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + 0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (1) * (p.m1 * p.m1 + 2 * p.m1) + (1) * (p.m1 * p.m1) + (p.r0) * (2 * p.m1) + (p.r0 * p.r0 - p.r0) * (2)) = (-(2 * p.m1)) * (p.r0 * p.r0 * p.r0 - 3 * p.r0 * p.r0 + 2 * p.r0) + (2) * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (-(p.r0 * p.m1) + p.m1 * p.m1 + 2 * p.m1) * (0 * (p.m1 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1) + 0 * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (1) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (p.r0) * (p.m1 * p.m1 + 2 * p.m1) + (1) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (p.r0) * (p.m1 * p.m1) + (p.r0 * p.r0 - p.r0) * (2 * p.m1) + (p.r0 * p.r0 * p.r0 - 2 * p.r0 * p.r0) * (2)) = (-(2 * p.m1)) * (p.r0 * p.r0 * p.r0 * p.r0 - 4 * p.r0 * p.r0 * p.r0 + 4 * p.r0 * p.r0) + (2) * (p.m1 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1)
          ring))

theorem pr_6_4 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨6, by decide⟩) (VV p ⟨4, by decide⟩) l = ab.1 * ZA p ⟨6, by decide⟩ l + ab.2 * ZB p ⟨4, by decide⟩ l :=
  incl_of_scaled (a := (-(2 * p.m2))) (b := (2)) m44 g.d18
    (fin8_all
      (by show (-(p.r0 * p.m2) + p.m2 * p.m2 + 2 * p.m2) * (0 * (2)) = (-(2 * p.m2)) * 0 + (2) * 0
          ring)
      (by show (-(p.r0 * p.m2) + p.m2 * p.m2 + 2 * p.m2) * (0 * (2 * p.m2) + 0 * (2)) = (-(2 * p.m2)) * (2) + (2) * (2 * p.m2)
          ring)
      (by show (-(p.r0 * p.m2) + p.m2 * p.m2 + 2 * p.m2) * (0 * (p.m2 * p.m2) + 0 * (2 * p.m2) + (1) * (2)) = (-(2 * p.m2)) * (p.r0 - 2) + (2) * (p.m2 * p.m2)
          ring)
      (by show (-(p.r0 * p.m2) + p.m2 * p.m2 + 2 * p.m2) * (0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2) + (1) * (2 * p.m2) + (p.r0) * (2)) = (-(2 * p.m2)) * (p.r0 * p.r0 - 2 * p.r0) + (2) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (-(p.r0 * p.m2) + p.m2 * p.m2 + 2 * p.m2) * (0 * (p.m2 * p.m2 + 2 * p.m2) + (1) * (2)) = (-(2 * p.m2)) * (p.r0) + (2) * (p.m2 * p.m2 + 2 * p.m2)
          ring)
      (by show (-(p.r0 * p.m2) + p.m2 * p.m2 + 2 * p.m2) * (0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2 + 2 * p.m2) + (1) * (2 * p.m2) + (p.r0) * (2)) = (-(2 * p.m2)) * (p.r0 * p.r0 - 2 * p.r0) + (2) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (-(p.r0 * p.m2) + p.m2 * p.m2 + 2 * p.m2) * (0 * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (1) * (p.m2 * p.m2 + 2 * p.m2) + (1) * (p.m2 * p.m2) + (p.r0) * (2 * p.m2) + (p.r0 * p.r0 - p.r0) * (2)) = (-(2 * p.m2)) * (p.r0 * p.r0 * p.r0 - 3 * p.r0 * p.r0 + 2 * p.r0) + (2) * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (-(p.r0 * p.m2) + p.m2 * p.m2 + 2 * p.m2) * (0 * (p.m2 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (1) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (p.r0) * (p.m2 * p.m2 + 2 * p.m2) + (1) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (p.r0) * (p.m2 * p.m2) + (p.r0 * p.r0 - p.r0) * (2 * p.m2) + (p.r0 * p.r0 * p.r0 - 2 * p.r0 * p.r0) * (2)) = (-(2 * p.m2)) * (p.r0 * p.r0 * p.r0 * p.r0 - 4 * p.r0 * p.r0 * p.r0 + 4 * p.r0 * p.r0) + (2) * (p.m2 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2)
          ring))

theorem pr_6_5 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨6, by decide⟩) (VV p ⟨5, by decide⟩) l = ab.1 * ZA p ⟨6, by decide⟩ l + ab.2 * ZB p ⟨5, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0) = 0 * (2) + 0 * 0
          ring)
      (by show (1) * (0 * (1) + 0 * 0 + (1) * 0) = 0 * (p.r0 - 2) + 0 * (1)
          ring)
      (by show (1) * (0 * (p.s0) + 0 * (1) + (1) * 0 + (p.r0) * 0) = 0 * (p.r0 * p.r0 - 2 * p.r0) + 0 * (p.s0)
          ring)
      (by show (1) * (0 * (-(1)) + (1) * 0) = 0 * (p.r0) + 0 * (-(1))
          ring)
      (by show (1) * (0 * (-(p.s0)) + 0 * (-(1)) + (1) * 0 + (p.r0) * 0) = 0 * (p.r0 * p.r0 - 2 * p.r0) + 0 * (-(p.s0))
          ring)
      (by show (1) * (0 * (-(p.s0 * p.s0) - p.s0) + 0 * (-(p.s0)) + (1) * (-(1)) + (1) * (1) + (p.r0) * 0 + (p.r0 * p.r0 - p.r0) * 0) = 0 * (p.r0 * p.r0 * p.r0 - 3 * p.r0 * p.r0 + 2 * p.r0) + 0 * (-(p.s0 * p.s0) - p.s0)
          ring)
      (by show (1) * (0 * (-(p.s0 * p.s0 * p.s0) - 2 * p.s0 * p.s0) + 0 * (-(p.s0 * p.s0) - p.s0) + (1) * (-(p.s0)) + (p.r0) * (-(1)) + (1) * (p.s0) + (p.r0) * (1) + (p.r0 * p.r0 - p.r0) * 0 + (p.r0 * p.r0 * p.r0 - 2 * p.r0 * p.r0) * 0) = 0 * (p.r0 * p.r0 * p.r0 * p.r0 - 4 * p.r0 * p.r0 * p.r0 + 4 * p.r0 * p.r0) + 0 * (-(p.s0 * p.s0 * p.s0) - 2 * p.s0 * p.s0)
          ring))

theorem pr_6_6 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨6, by decide⟩) (VV p ⟨6, by decide⟩) l = ab.1 * ZA p ⟨6, by decide⟩ l + ab.2 * ZB p ⟨6, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0) = 0 * (2) + 0 * 0
          ring)
      (by show (1) * (0 * (1) + 0 * 0 + (1) * 0) = 0 * (p.r0 - 2) + 0 * (1)
          ring)
      (by show (1) * (0 * (p.s1) + 0 * (1) + (1) * 0 + (p.r0) * 0) = 0 * (p.r0 * p.r0 - 2 * p.r0) + 0 * (p.s1)
          ring)
      (by show (1) * (0 * (-(1)) + (1) * 0) = 0 * (p.r0) + 0 * (-(1))
          ring)
      (by show (1) * (0 * (-(p.s1)) + 0 * (-(1)) + (1) * 0 + (p.r0) * 0) = 0 * (p.r0 * p.r0 - 2 * p.r0) + 0 * (-(p.s1))
          ring)
      (by show (1) * (0 * (-(p.s1 * p.s1) - p.s1) + 0 * (-(p.s1)) + (1) * (-(1)) + (1) * (1) + (p.r0) * 0 + (p.r0 * p.r0 - p.r0) * 0) = 0 * (p.r0 * p.r0 * p.r0 - 3 * p.r0 * p.r0 + 2 * p.r0) + 0 * (-(p.s1 * p.s1) - p.s1)
          ring)
      (by show (1) * (0 * (-(p.s1 * p.s1 * p.s1) - 2 * p.s1 * p.s1) + 0 * (-(p.s1 * p.s1) - p.s1) + (1) * (-(p.s1)) + (p.r0) * (-(1)) + (1) * (p.s1) + (p.r0) * (1) + (p.r0 * p.r0 - p.r0) * 0 + (p.r0 * p.r0 * p.r0 - 2 * p.r0 * p.r0) * 0) = 0 * (p.r0 * p.r0 * p.r0 * p.r0 - 4 * p.r0 * p.r0 * p.r0 + 4 * p.r0 * p.r0) + 0 * (-(p.s1 * p.s1 * p.s1) - 2 * p.s1 * p.s1)
          ring))

theorem pr_6_7 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨6, by decide⟩) (VV p ⟨7, by decide⟩) l = ab.1 * ZA p ⟨6, by decide⟩ l + ab.2 * ZB p ⟨7, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0) = 0 * (2) + 0 * 0
          ring)
      (by show (1) * (0 * (1) + 0 * 0 + (1) * 0) = 0 * (p.r0 - 2) + 0 * (1)
          ring)
      (by show (1) * (0 * (p.s2) + 0 * (1) + (1) * 0 + (p.r0) * 0) = 0 * (p.r0 * p.r0 - 2 * p.r0) + 0 * (p.s2)
          ring)
      (by show (1) * (0 * (-(1)) + (1) * 0) = 0 * (p.r0) + 0 * (-(1))
          ring)
      (by show (1) * (0 * (-(p.s2)) + 0 * (-(1)) + (1) * 0 + (p.r0) * 0) = 0 * (p.r0 * p.r0 - 2 * p.r0) + 0 * (-(p.s2))
          ring)
      (by show (1) * (0 * (-(p.s2 * p.s2) - p.s2) + 0 * (-(p.s2)) + (1) * (-(1)) + (1) * (1) + (p.r0) * 0 + (p.r0 * p.r0 - p.r0) * 0) = 0 * (p.r0 * p.r0 * p.r0 - 3 * p.r0 * p.r0 + 2 * p.r0) + 0 * (-(p.s2 * p.s2) - p.s2)
          ring)
      (by show (1) * (0 * (-(p.s2 * p.s2 * p.s2) - 2 * p.s2 * p.s2) + 0 * (-(p.s2 * p.s2) - p.s2) + (1) * (-(p.s2)) + (p.r0) * (-(1)) + (1) * (p.s2) + (p.r0) * (1) + (p.r0 * p.r0 - p.r0) * 0 + (p.r0 * p.r0 * p.r0 - 2 * p.r0 * p.r0) * 0) = 0 * (p.r0 * p.r0 * p.r0 * p.r0 - 4 * p.r0 * p.r0 * p.r0 + 4 * p.r0 * p.r0) + 0 * (-(p.s2 * p.s2 * p.s2) - 2 * p.s2 * p.s2)
          ring))

theorem pr_7_0 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨7, by decide⟩) (VV p ⟨0, by decide⟩) l = ab.1 * ZA p ⟨7, by decide⟩ l + ab.2 * ZB p ⟨0, by decide⟩ l :=
  incl_of_scaled (a := (1)) (b := (-(2))) m44 g.d19
    (fin8_all
      (by show (p.r1 - 2) * (0 * (1)) = (1) * 0 + (-(2)) * 0
          ring)
      (by show (p.r1 - 2) * (0 * 0 + 0 * (1)) = (1) * (2) + (-(2)) * (1)
          ring)
      (by show (p.r1 - 2) * (0 * 0 + 0 * 0 + (1) * (1)) = (1) * (p.r1 - 2) + (-(2)) * 0
          ring)
      (by show (p.r1 - 2) * (0 * 0 + 0 * 0 + (1) * 0 + (p.r1) * (1)) = (1) * (p.r1 * p.r1 - 2 * p.r1) + (-(2)) * 0
          ring)
      (by show (p.r1 - 2) * (0 * 0 + (1) * (1)) = (1) * (p.r1) + (-(2)) * (1)
          ring)
      (by show (p.r1 - 2) * (0 * 0 + 0 * 0 + (1) * 0 + (p.r1) * (1)) = (1) * (p.r1 * p.r1 - 2 * p.r1) + (-(2)) * 0
          ring)
      (by show (p.r1 - 2) * (0 * 0 + 0 * 0 + (1) * 0 + (1) * 0 + (p.r1) * 0 + (p.r1 * p.r1 - p.r1) * (1)) = (1) * (p.r1 * p.r1 * p.r1 - 3 * p.r1 * p.r1 + 2 * p.r1) + (-(2)) * 0
          ring)
      (by show (p.r1 - 2) * (0 * 0 + 0 * 0 + (1) * 0 + (p.r1) * 0 + (1) * 0 + (p.r1) * 0 + (p.r1 * p.r1 - p.r1) * 0 + (p.r1 * p.r1 * p.r1 - 2 * p.r1 * p.r1) * (1)) = (1) * (p.r1 * p.r1 * p.r1 * p.r1 - 4 * p.r1 * p.r1 * p.r1 + 4 * p.r1 * p.r1) + (-(2)) * 0
          ring))

theorem pr_7_1 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨7, by decide⟩) (VV p ⟨1, by decide⟩) l = ab.1 * ZA p ⟨7, by decide⟩ l + ab.2 * ZB p ⟨1, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0) = 0 * (2) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + (1) * 0) = 0 * (p.r1 - 2) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + (1) * 0 + (p.r1) * 0) = 0 * (p.r1 * p.r1 - 2 * p.r1) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + (1) * 0) = 0 * (p.r1) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + (1) * 0 + (p.r1) * 0) = 0 * (p.r1 * p.r1 - 2 * p.r1) + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0 + (1) * 0 + (1) * 0 + (p.r1) * 0 + (p.r1 * p.r1 - p.r1) * 0) = 0 * (p.r1 * p.r1 * p.r1 - 3 * p.r1 * p.r1 + 2 * p.r1) + 0 * 0
          ring)
      (by show (1) * (0 * (1) + 0 * 0 + (1) * 0 + (p.r1) * 0 + (1) * 0 + (p.r1) * 0 + (p.r1 * p.r1 - p.r1) * 0 + (p.r1 * p.r1 * p.r1 - 2 * p.r1 * p.r1) * 0) = 0 * (p.r1 * p.r1 * p.r1 * p.r1 - 4 * p.r1 * p.r1 * p.r1 + 4 * p.r1 * p.r1) + 0 * (1)
          ring))

theorem pr_7_2 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨7, by decide⟩) (VV p ⟨2, by decide⟩) l = ab.1 * ZA p ⟨7, by decide⟩ l + ab.2 * ZB p ⟨2, by decide⟩ l :=
  incl_of_scaled (a := (-(2 * p.m0))) (b := (2)) m44 g.d20
    (fin8_all
      (by show (-(p.r1 * p.m0) + p.m0 * p.m0 + 2 * p.m0) * (0 * (2)) = (-(2 * p.m0)) * 0 + (2) * 0
          ring)
      (by show (-(p.r1 * p.m0) + p.m0 * p.m0 + 2 * p.m0) * (0 * (2 * p.m0) + 0 * (2)) = (-(2 * p.m0)) * (2) + (2) * (2 * p.m0)
          ring)
      (by show (-(p.r1 * p.m0) + p.m0 * p.m0 + 2 * p.m0) * (0 * (p.m0 * p.m0) + 0 * (2 * p.m0) + (1) * (2)) = (-(2 * p.m0)) * (p.r1 - 2) + (2) * (p.m0 * p.m0)
          ring)
      (by show (-(p.r1 * p.m0) + p.m0 * p.m0 + 2 * p.m0) * (0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + 0 * (p.m0 * p.m0) + (1) * (2 * p.m0) + (p.r1) * (2)) = (-(2 * p.m0)) * (p.r1 * p.r1 - 2 * p.r1) + (2) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (-(p.r1 * p.m0) + p.m0 * p.m0 + 2 * p.m0) * (0 * (p.m0 * p.m0 + 2 * p.m0) + (1) * (2)) = (-(2 * p.m0)) * (p.r1) + (2) * (p.m0 * p.m0 + 2 * p.m0)
          ring)
      (by show (-(p.r1 * p.m0) + p.m0 * p.m0 + 2 * p.m0) * (0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + 0 * (p.m0 * p.m0 + 2 * p.m0) + (1) * (2 * p.m0) + (p.r1) * (2)) = (-(2 * p.m0)) * (p.r1 * p.r1 - 2 * p.r1) + (2) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (-(p.r1 * p.m0) + p.m0 * p.m0 + 2 * p.m0) * (0 * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + 0 * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (1) * (p.m0 * p.m0 + 2 * p.m0) + (1) * (p.m0 * p.m0) + (p.r1) * (2 * p.m0) + (p.r1 * p.r1 - p.r1) * (2)) = (-(2 * p.m0)) * (p.r1 * p.r1 * p.r1 - 3 * p.r1 * p.r1 + 2 * p.r1) + (2) * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0)
          ring)
      (by show (-(p.r1 * p.m0) + p.m0 * p.m0 + 2 * p.m0) * (0 * (p.m0 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0) + 0 * (p.m0 * p.m0 * p.m0 * p.m0 + 3 * p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (1) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (p.r1) * (p.m0 * p.m0 + 2 * p.m0) + (1) * (p.m0 * p.m0 * p.m0 + 2 * p.m0 * p.m0) + (p.r1) * (p.m0 * p.m0) + (p.r1 * p.r1 - p.r1) * (2 * p.m0) + (p.r1 * p.r1 * p.r1 - 2 * p.r1 * p.r1) * (2)) = (-(2 * p.m0)) * (p.r1 * p.r1 * p.r1 * p.r1 - 4 * p.r1 * p.r1 * p.r1 + 4 * p.r1 * p.r1) + (2) * (p.m0 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0 * p.m0 + 4 * p.m0 * p.m0 * p.m0)
          ring))

theorem pr_7_3 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨7, by decide⟩) (VV p ⟨3, by decide⟩) l = ab.1 * ZA p ⟨7, by decide⟩ l + ab.2 * ZB p ⟨3, by decide⟩ l :=
  incl_of_scaled (a := (-(2 * p.m1))) (b := (2)) m44 g.d21
    (fin8_all
      (by show (-(p.r1 * p.m1) + p.m1 * p.m1 + 2 * p.m1) * (0 * (2)) = (-(2 * p.m1)) * 0 + (2) * 0
          ring)
      (by show (-(p.r1 * p.m1) + p.m1 * p.m1 + 2 * p.m1) * (0 * (2 * p.m1) + 0 * (2)) = (-(2 * p.m1)) * (2) + (2) * (2 * p.m1)
          ring)
      (by show (-(p.r1 * p.m1) + p.m1 * p.m1 + 2 * p.m1) * (0 * (p.m1 * p.m1) + 0 * (2 * p.m1) + (1) * (2)) = (-(2 * p.m1)) * (p.r1 - 2) + (2) * (p.m1 * p.m1)
          ring)
      (by show (-(p.r1 * p.m1) + p.m1 * p.m1 + 2 * p.m1) * (0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + 0 * (p.m1 * p.m1) + (1) * (2 * p.m1) + (p.r1) * (2)) = (-(2 * p.m1)) * (p.r1 * p.r1 - 2 * p.r1) + (2) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (-(p.r1 * p.m1) + p.m1 * p.m1 + 2 * p.m1) * (0 * (p.m1 * p.m1 + 2 * p.m1) + (1) * (2)) = (-(2 * p.m1)) * (p.r1) + (2) * (p.m1 * p.m1 + 2 * p.m1)
          ring)
      (by show (-(p.r1 * p.m1) + p.m1 * p.m1 + 2 * p.m1) * (0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + 0 * (p.m1 * p.m1 + 2 * p.m1) + (1) * (2 * p.m1) + (p.r1) * (2)) = (-(2 * p.m1)) * (p.r1 * p.r1 - 2 * p.r1) + (2) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (-(p.r1 * p.m1) + p.m1 * p.m1 + 2 * p.m1) * (0 * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + 0 * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (1) * (p.m1 * p.m1 + 2 * p.m1) + (1) * (p.m1 * p.m1) + (p.r1) * (2 * p.m1) + (p.r1 * p.r1 - p.r1) * (2)) = (-(2 * p.m1)) * (p.r1 * p.r1 * p.r1 - 3 * p.r1 * p.r1 + 2 * p.r1) + (2) * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1)
          ring)
      (by show (-(p.r1 * p.m1) + p.m1 * p.m1 + 2 * p.m1) * (0 * (p.m1 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1) + 0 * (p.m1 * p.m1 * p.m1 * p.m1 + 3 * p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (1) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (p.r1) * (p.m1 * p.m1 + 2 * p.m1) + (1) * (p.m1 * p.m1 * p.m1 + 2 * p.m1 * p.m1) + (p.r1) * (p.m1 * p.m1) + (p.r1 * p.r1 - p.r1) * (2 * p.m1) + (p.r1 * p.r1 * p.r1 - 2 * p.r1 * p.r1) * (2)) = (-(2 * p.m1)) * (p.r1 * p.r1 * p.r1 * p.r1 - 4 * p.r1 * p.r1 * p.r1 + 4 * p.r1 * p.r1) + (2) * (p.m1 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1 * p.m1 + 4 * p.m1 * p.m1 * p.m1)
          ring))

theorem pr_7_4 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨7, by decide⟩) (VV p ⟨4, by decide⟩) l = ab.1 * ZA p ⟨7, by decide⟩ l + ab.2 * ZB p ⟨4, by decide⟩ l :=
  incl_of_scaled (a := (-(2 * p.m2))) (b := (2)) m44 g.d22
    (fin8_all
      (by show (-(p.r1 * p.m2) + p.m2 * p.m2 + 2 * p.m2) * (0 * (2)) = (-(2 * p.m2)) * 0 + (2) * 0
          ring)
      (by show (-(p.r1 * p.m2) + p.m2 * p.m2 + 2 * p.m2) * (0 * (2 * p.m2) + 0 * (2)) = (-(2 * p.m2)) * (2) + (2) * (2 * p.m2)
          ring)
      (by show (-(p.r1 * p.m2) + p.m2 * p.m2 + 2 * p.m2) * (0 * (p.m2 * p.m2) + 0 * (2 * p.m2) + (1) * (2)) = (-(2 * p.m2)) * (p.r1 - 2) + (2) * (p.m2 * p.m2)
          ring)
      (by show (-(p.r1 * p.m2) + p.m2 * p.m2 + 2 * p.m2) * (0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2) + (1) * (2 * p.m2) + (p.r1) * (2)) = (-(2 * p.m2)) * (p.r1 * p.r1 - 2 * p.r1) + (2) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (-(p.r1 * p.m2) + p.m2 * p.m2 + 2 * p.m2) * (0 * (p.m2 * p.m2 + 2 * p.m2) + (1) * (2)) = (-(2 * p.m2)) * (p.r1) + (2) * (p.m2 * p.m2 + 2 * p.m2)
          ring)
      (by show (-(p.r1 * p.m2) + p.m2 * p.m2 + 2 * p.m2) * (0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2 + 2 * p.m2) + (1) * (2 * p.m2) + (p.r1) * (2)) = (-(2 * p.m2)) * (p.r1 * p.r1 - 2 * p.r1) + (2) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (-(p.r1 * p.m2) + p.m2 * p.m2 + 2 * p.m2) * (0 * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (1) * (p.m2 * p.m2 + 2 * p.m2) + (1) * (p.m2 * p.m2) + (p.r1) * (2 * p.m2) + (p.r1 * p.r1 - p.r1) * (2)) = (-(2 * p.m2)) * (p.r1 * p.r1 * p.r1 - 3 * p.r1 * p.r1 + 2 * p.r1) + (2) * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2)
          ring)
      (by show (-(p.r1 * p.m2) + p.m2 * p.m2 + 2 * p.m2) * (0 * (p.m2 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2) + 0 * (p.m2 * p.m2 * p.m2 * p.m2 + 3 * p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (1) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (p.r1) * (p.m2 * p.m2 + 2 * p.m2) + (1) * (p.m2 * p.m2 * p.m2 + 2 * p.m2 * p.m2) + (p.r1) * (p.m2 * p.m2) + (p.r1 * p.r1 - p.r1) * (2 * p.m2) + (p.r1 * p.r1 * p.r1 - 2 * p.r1 * p.r1) * (2)) = (-(2 * p.m2)) * (p.r1 * p.r1 * p.r1 * p.r1 - 4 * p.r1 * p.r1 * p.r1 + 4 * p.r1 * p.r1) + (2) * (p.m2 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2 * p.m2 + 4 * p.m2 * p.m2 * p.m2)
          ring))

theorem pr_7_5 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨7, by decide⟩) (VV p ⟨5, by decide⟩) l = ab.1 * ZA p ⟨7, by decide⟩ l + ab.2 * ZB p ⟨5, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0) = 0 * (2) + 0 * 0
          ring)
      (by show (1) * (0 * (1) + 0 * 0 + (1) * 0) = 0 * (p.r1 - 2) + 0 * (1)
          ring)
      (by show (1) * (0 * (p.s0) + 0 * (1) + (1) * 0 + (p.r1) * 0) = 0 * (p.r1 * p.r1 - 2 * p.r1) + 0 * (p.s0)
          ring)
      (by show (1) * (0 * (-(1)) + (1) * 0) = 0 * (p.r1) + 0 * (-(1))
          ring)
      (by show (1) * (0 * (-(p.s0)) + 0 * (-(1)) + (1) * 0 + (p.r1) * 0) = 0 * (p.r1 * p.r1 - 2 * p.r1) + 0 * (-(p.s0))
          ring)
      (by show (1) * (0 * (-(p.s0 * p.s0) - p.s0) + 0 * (-(p.s0)) + (1) * (-(1)) + (1) * (1) + (p.r1) * 0 + (p.r1 * p.r1 - p.r1) * 0) = 0 * (p.r1 * p.r1 * p.r1 - 3 * p.r1 * p.r1 + 2 * p.r1) + 0 * (-(p.s0 * p.s0) - p.s0)
          ring)
      (by show (1) * (0 * (-(p.s0 * p.s0 * p.s0) - 2 * p.s0 * p.s0) + 0 * (-(p.s0 * p.s0) - p.s0) + (1) * (-(p.s0)) + (p.r1) * (-(1)) + (1) * (p.s0) + (p.r1) * (1) + (p.r1 * p.r1 - p.r1) * 0 + (p.r1 * p.r1 * p.r1 - 2 * p.r1 * p.r1) * 0) = 0 * (p.r1 * p.r1 * p.r1 * p.r1 - 4 * p.r1 * p.r1 * p.r1 + 4 * p.r1 * p.r1) + 0 * (-(p.s0 * p.s0 * p.s0) - 2 * p.s0 * p.s0)
          ring))

theorem pr_7_6 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨7, by decide⟩) (VV p ⟨6, by decide⟩) l = ab.1 * ZA p ⟨7, by decide⟩ l + ab.2 * ZB p ⟨6, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0) = 0 * (2) + 0 * 0
          ring)
      (by show (1) * (0 * (1) + 0 * 0 + (1) * 0) = 0 * (p.r1 - 2) + 0 * (1)
          ring)
      (by show (1) * (0 * (p.s1) + 0 * (1) + (1) * 0 + (p.r1) * 0) = 0 * (p.r1 * p.r1 - 2 * p.r1) + 0 * (p.s1)
          ring)
      (by show (1) * (0 * (-(1)) + (1) * 0) = 0 * (p.r1) + 0 * (-(1))
          ring)
      (by show (1) * (0 * (-(p.s1)) + 0 * (-(1)) + (1) * 0 + (p.r1) * 0) = 0 * (p.r1 * p.r1 - 2 * p.r1) + 0 * (-(p.s1))
          ring)
      (by show (1) * (0 * (-(p.s1 * p.s1) - p.s1) + 0 * (-(p.s1)) + (1) * (-(1)) + (1) * (1) + (p.r1) * 0 + (p.r1 * p.r1 - p.r1) * 0) = 0 * (p.r1 * p.r1 * p.r1 - 3 * p.r1 * p.r1 + 2 * p.r1) + 0 * (-(p.s1 * p.s1) - p.s1)
          ring)
      (by show (1) * (0 * (-(p.s1 * p.s1 * p.s1) - 2 * p.s1 * p.s1) + 0 * (-(p.s1 * p.s1) - p.s1) + (1) * (-(p.s1)) + (p.r1) * (-(1)) + (1) * (p.s1) + (p.r1) * (1) + (p.r1 * p.r1 - p.r1) * 0 + (p.r1 * p.r1 * p.r1 - 2 * p.r1 * p.r1) * 0) = 0 * (p.r1 * p.r1 * p.r1 * p.r1 - 4 * p.r1 * p.r1 * p.r1 + 4 * p.r1 * p.r1) + 0 * (-(p.s1 * p.s1 * p.s1) - 2 * p.s1 * p.s1)
          ring))

theorem pr_7_7 (p : Prm K) (g : Good p) :
    ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p ⟨7, by decide⟩) (VV p ⟨7, by decide⟩) l = ab.1 * ZA p ⟨7, by decide⟩ l + ab.2 * ZB p ⟨7, by decide⟩ l :=
  incl_of_scaled (a := 0) (b := 0) m44 one_ne'
    (fin8_all
      (by show (1) * (0 * 0) = 0 * 0 + 0 * 0
          ring)
      (by show (1) * (0 * 0 + 0 * 0) = 0 * (2) + 0 * 0
          ring)
      (by show (1) * (0 * (1) + 0 * 0 + (1) * 0) = 0 * (p.r1 - 2) + 0 * (1)
          ring)
      (by show (1) * (0 * (p.s2) + 0 * (1) + (1) * 0 + (p.r1) * 0) = 0 * (p.r1 * p.r1 - 2 * p.r1) + 0 * (p.s2)
          ring)
      (by show (1) * (0 * (-(1)) + (1) * 0) = 0 * (p.r1) + 0 * (-(1))
          ring)
      (by show (1) * (0 * (-(p.s2)) + 0 * (-(1)) + (1) * 0 + (p.r1) * 0) = 0 * (p.r1 * p.r1 - 2 * p.r1) + 0 * (-(p.s2))
          ring)
      (by show (1) * (0 * (-(p.s2 * p.s2) - p.s2) + 0 * (-(p.s2)) + (1) * (-(1)) + (1) * (1) + (p.r1) * 0 + (p.r1 * p.r1 - p.r1) * 0) = 0 * (p.r1 * p.r1 * p.r1 - 3 * p.r1 * p.r1 + 2 * p.r1) + 0 * (-(p.s2 * p.s2) - p.s2)
          ring)
      (by show (1) * (0 * (-(p.s2 * p.s2 * p.s2) - 2 * p.s2 * p.s2) + 0 * (-(p.s2 * p.s2) - p.s2) + (1) * (-(p.s2)) + (p.r1) * (-(1)) + (1) * (p.s2) + (p.r1) * (1) + (p.r1 * p.r1 - p.r1) * 0 + (p.r1 * p.r1 * p.r1 - 2 * p.r1 * p.r1) * 0) = 0 * (p.r1 * p.r1 * p.r1 * p.r1 - 4 * p.r1 * p.r1 * p.r1 + 4 * p.r1 * p.r1) + 0 * (-(p.s2 * p.s2 * p.s2) - 2 * p.s2 * p.s2)
          ring))

theorem pairs (p : Prm K) (g : Good p) :
    ∀ i j, ∃ ab : K × K, ∀ l, bil (jTK K 4 4) (UU p i) (VV p j) l = ab.1 * ZA p i l + ab.2 * ZB p j l :=
  fin8_all
    (fin8_all (pr_0_0 p g) (pr_0_1 p g) (pr_0_2 p g) (pr_0_3 p g) (pr_0_4 p g) (pr_0_5 p g) (pr_0_6 p g) (pr_0_7 p g))
    (fin8_all (pr_1_0 p g) (pr_1_1 p g) (pr_1_2 p g) (pr_1_3 p g) (pr_1_4 p g) (pr_1_5 p g) (pr_1_6 p g) (pr_1_7 p g))
    (fin8_all (pr_2_0 p g) (pr_2_1 p g) (pr_2_2 p g) (pr_2_3 p g) (pr_2_4 p g) (pr_2_5 p g) (pr_2_6 p g) (pr_2_7 p g))
    (fin8_all (pr_3_0 p g) (pr_3_1 p g) (pr_3_2 p g) (pr_3_3 p g) (pr_3_4 p g) (pr_3_5 p g) (pr_3_6 p g) (pr_3_7 p g))
    (fin8_all (pr_4_0 p g) (pr_4_1 p g) (pr_4_2 p g) (pr_4_3 p g) (pr_4_4 p g) (pr_4_5 p g) (pr_4_6 p g) (pr_4_7 p g))
    (fin8_all (pr_5_0 p g) (pr_5_1 p g) (pr_5_2 p g) (pr_5_3 p g) (pr_5_4 p g) (pr_5_5 p g) (pr_5_6 p g) (pr_5_7 p g))
    (fin8_all (pr_6_0 p g) (pr_6_1 p g) (pr_6_2 p g) (pr_6_3 p g) (pr_6_4 p g) (pr_6_5 p g) (pr_6_6 p g) (pr_6_7 p g))
    (fin8_all (pr_7_0 p g) (pr_7_1 p g) (pr_7_2 p g) (pr_7_3 p g) (pr_7_4 p g) (pr_7_5 p g) (pr_7_6 p g) (pr_7_7 p g))

theorem upper (p : Prm K) (g : Good p) : LocalAlgebraRank.Foundations.BilinRankLE (bil (jTK K 4 4)) 16 :=
  config_rank (jTK K 4 4) (UU p) (VV p) (ZA p) (ZB p) (spanU p g) (spanV p g) (pairs p g)

def mkP (q : Fin 7 → K) : Prm K :=
  ⟨q ⟨0, by decide⟩, q ⟨1, by decide⟩, q ⟨2, by decide⟩, q ⟨3, by decide⟩, q ⟨4, by decide⟩, q ⟨5, by decide⟩, q ⟨6, by decide⟩, (2 + q ⟨5, by decide⟩ - q ⟨4, by decide⟩), (2 + q ⟨6, by decide⟩ - q ⟨4, by decide⟩), (q ⟨0, by decide⟩ - q ⟨4, by decide⟩), (q ⟨1, by decide⟩ - q ⟨4, by decide⟩), (q ⟨2, by decide⟩ - q ⟨4, by decide⟩)⟩

theorem good (h2 : (2 : K) ≠ 0) (q : Fin 7 → K) (hq : ∀ i j, q i = q j → i = j) : Good (mkP q) :=
  { h2 := h2,
    d0 := ne_zero_of_eq (show ((q ⟨0, by decide⟩ - q ⟨4, by decide⟩)) = (q ⟨0, by decide⟩ - q ⟨4, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨0, by decide⟩ ⟨4, by decide⟩ rfl)),
    d1 := ne_zero_of_eq (show ((q ⟨1, by decide⟩ - q ⟨4, by decide⟩)) = (q ⟨1, by decide⟩ - q ⟨4, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨1, by decide⟩ ⟨4, by decide⟩ rfl)),
    d2 := ne_zero_of_eq (show ((q ⟨2, by decide⟩ - q ⟨4, by decide⟩)) = (q ⟨2, by decide⟩ - q ⟨4, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨2, by decide⟩ ⟨4, by decide⟩ rfl)),
    d3 := ne_zero_of_eq (show (q ⟨0, by decide⟩ - q ⟨4, by decide⟩) = (q ⟨0, by decide⟩ - q ⟨4, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨0, by decide⟩ ⟨4, by decide⟩ rfl)),
    d4 := ne_zero_of_eq (show (q ⟨0, by decide⟩ - q ⟨5, by decide⟩) = (q ⟨0, by decide⟩ - q ⟨5, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨0, by decide⟩ ⟨5, by decide⟩ rfl)),
    d5 := ne_zero_of_eq (show (q ⟨0, by decide⟩ - q ⟨6, by decide⟩) = (q ⟨0, by decide⟩ - q ⟨6, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨0, by decide⟩ ⟨6, by decide⟩ rfl)),
    d6 := ne_zero_of_eq (show (q ⟨1, by decide⟩ - q ⟨4, by decide⟩) = (q ⟨1, by decide⟩ - q ⟨4, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨1, by decide⟩ ⟨4, by decide⟩ rfl)),
    d7 := ne_zero_of_eq (show (q ⟨1, by decide⟩ - q ⟨5, by decide⟩) = (q ⟨1, by decide⟩ - q ⟨5, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨1, by decide⟩ ⟨5, by decide⟩ rfl)),
    d8 := ne_zero_of_eq (show (q ⟨1, by decide⟩ - q ⟨6, by decide⟩) = (q ⟨1, by decide⟩ - q ⟨6, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨1, by decide⟩ ⟨6, by decide⟩ rfl)),
    d9 := ne_zero_of_eq (show (q ⟨2, by decide⟩ - q ⟨4, by decide⟩) = (q ⟨2, by decide⟩ - q ⟨4, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨2, by decide⟩ ⟨4, by decide⟩ rfl)),
    d10 := ne_zero_of_eq (show (q ⟨2, by decide⟩ - q ⟨5, by decide⟩) = (q ⟨2, by decide⟩ - q ⟨5, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨2, by decide⟩ ⟨5, by decide⟩ rfl)),
    d11 := ne_zero_of_eq (show (q ⟨2, by decide⟩ - q ⟨6, by decide⟩) = (q ⟨2, by decide⟩ - q ⟨6, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨2, by decide⟩ ⟨6, by decide⟩ rfl)),
    d12 := ne_zero_of_eq (show (q ⟨3, by decide⟩ - q ⟨4, by decide⟩) = (q ⟨3, by decide⟩ - q ⟨4, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨3, by decide⟩ ⟨4, by decide⟩ rfl)),
    d13 := ne_zero_of_eq (show (q ⟨3, by decide⟩ - q ⟨5, by decide⟩) = (q ⟨3, by decide⟩ - q ⟨5, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨3, by decide⟩ ⟨5, by decide⟩ rfl)),
    d14 := ne_zero_of_eq (show (q ⟨3, by decide⟩ - q ⟨6, by decide⟩) = (q ⟨3, by decide⟩ - q ⟨6, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨3, by decide⟩ ⟨6, by decide⟩ rfl)),
    d15 := ne_zero_of_eq (show ((2 + q ⟨5, by decide⟩ - q ⟨4, by decide⟩) - 2) = (q ⟨5, by decide⟩ - q ⟨4, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨5, by decide⟩ ⟨4, by decide⟩ rfl)),
    d16 := ne_zero_of_eq (show (-((2 + q ⟨5, by decide⟩ - q ⟨4, by decide⟩) * (q ⟨0, by decide⟩ - q ⟨4, by decide⟩)) + (q ⟨0, by decide⟩ - q ⟨4, by decide⟩) * (q ⟨0, by decide⟩ - q ⟨4, by decide⟩) + 2 * (q ⟨0, by decide⟩ - q ⟨4, by decide⟩)) = (q ⟨0, by decide⟩ - q ⟨4, by decide⟩) * (q ⟨0, by decide⟩ - q ⟨5, by decide⟩) by ring) (fmul_ne_zero (fsub_ne_zero (qne hq ⟨0, by decide⟩ ⟨4, by decide⟩ rfl)) (fsub_ne_zero (qne hq ⟨0, by decide⟩ ⟨5, by decide⟩ rfl))),
    d17 := ne_zero_of_eq (show (-((2 + q ⟨5, by decide⟩ - q ⟨4, by decide⟩) * (q ⟨1, by decide⟩ - q ⟨4, by decide⟩)) + (q ⟨1, by decide⟩ - q ⟨4, by decide⟩) * (q ⟨1, by decide⟩ - q ⟨4, by decide⟩) + 2 * (q ⟨1, by decide⟩ - q ⟨4, by decide⟩)) = (q ⟨1, by decide⟩ - q ⟨4, by decide⟩) * (q ⟨1, by decide⟩ - q ⟨5, by decide⟩) by ring) (fmul_ne_zero (fsub_ne_zero (qne hq ⟨1, by decide⟩ ⟨4, by decide⟩ rfl)) (fsub_ne_zero (qne hq ⟨1, by decide⟩ ⟨5, by decide⟩ rfl))),
    d18 := ne_zero_of_eq (show (-((2 + q ⟨5, by decide⟩ - q ⟨4, by decide⟩) * (q ⟨2, by decide⟩ - q ⟨4, by decide⟩)) + (q ⟨2, by decide⟩ - q ⟨4, by decide⟩) * (q ⟨2, by decide⟩ - q ⟨4, by decide⟩) + 2 * (q ⟨2, by decide⟩ - q ⟨4, by decide⟩)) = (q ⟨2, by decide⟩ - q ⟨4, by decide⟩) * (q ⟨2, by decide⟩ - q ⟨5, by decide⟩) by ring) (fmul_ne_zero (fsub_ne_zero (qne hq ⟨2, by decide⟩ ⟨4, by decide⟩ rfl)) (fsub_ne_zero (qne hq ⟨2, by decide⟩ ⟨5, by decide⟩ rfl))),
    d19 := ne_zero_of_eq (show ((2 + q ⟨6, by decide⟩ - q ⟨4, by decide⟩) - 2) = (q ⟨6, by decide⟩ - q ⟨4, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨6, by decide⟩ ⟨4, by decide⟩ rfl)),
    d20 := ne_zero_of_eq (show (-((2 + q ⟨6, by decide⟩ - q ⟨4, by decide⟩) * (q ⟨0, by decide⟩ - q ⟨4, by decide⟩)) + (q ⟨0, by decide⟩ - q ⟨4, by decide⟩) * (q ⟨0, by decide⟩ - q ⟨4, by decide⟩) + 2 * (q ⟨0, by decide⟩ - q ⟨4, by decide⟩)) = (q ⟨0, by decide⟩ - q ⟨4, by decide⟩) * (q ⟨0, by decide⟩ - q ⟨6, by decide⟩) by ring) (fmul_ne_zero (fsub_ne_zero (qne hq ⟨0, by decide⟩ ⟨4, by decide⟩ rfl)) (fsub_ne_zero (qne hq ⟨0, by decide⟩ ⟨6, by decide⟩ rfl))),
    d21 := ne_zero_of_eq (show (-((2 + q ⟨6, by decide⟩ - q ⟨4, by decide⟩) * (q ⟨1, by decide⟩ - q ⟨4, by decide⟩)) + (q ⟨1, by decide⟩ - q ⟨4, by decide⟩) * (q ⟨1, by decide⟩ - q ⟨4, by decide⟩) + 2 * (q ⟨1, by decide⟩ - q ⟨4, by decide⟩)) = (q ⟨1, by decide⟩ - q ⟨4, by decide⟩) * (q ⟨1, by decide⟩ - q ⟨6, by decide⟩) by ring) (fmul_ne_zero (fsub_ne_zero (qne hq ⟨1, by decide⟩ ⟨4, by decide⟩ rfl)) (fsub_ne_zero (qne hq ⟨1, by decide⟩ ⟨6, by decide⟩ rfl))),
    d22 := ne_zero_of_eq (show (-((2 + q ⟨6, by decide⟩ - q ⟨4, by decide⟩) * (q ⟨2, by decide⟩ - q ⟨4, by decide⟩)) + (q ⟨2, by decide⟩ - q ⟨4, by decide⟩) * (q ⟨2, by decide⟩ - q ⟨4, by decide⟩) + 2 * (q ⟨2, by decide⟩ - q ⟨4, by decide⟩)) = (q ⟨2, by decide⟩ - q ⟨4, by decide⟩) * (q ⟨2, by decide⟩ - q ⟨6, by decide⟩) by ring) (fmul_ne_zero (fsub_ne_zero (qne hq ⟨2, by decide⟩ ⟨4, by decide⟩ rfl)) (fsub_ne_zero (qne hq ⟨2, by decide⟩ ⟨6, by decide⟩ rfl))),
    d23 := ne_zero_of_eq (show (-(q ⟨0, by decide⟩) + q ⟨1, by decide⟩) = (q ⟨1, by decide⟩ - q ⟨0, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨1, by decide⟩ ⟨0, by decide⟩ rfl)),
    d24 := ne_zero_of_eq (show (-(q ⟨0, by decide⟩) + q ⟨2, by decide⟩) = (q ⟨2, by decide⟩ - q ⟨0, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨2, by decide⟩ ⟨0, by decide⟩ rfl)),
    d25 := ne_zero_of_eq (show (-(q ⟨0, by decide⟩) + q ⟨3, by decide⟩) = (q ⟨3, by decide⟩ - q ⟨0, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨3, by decide⟩ ⟨0, by decide⟩ rfl)),
    d26 := ne_zero_of_eq (show (-(q ⟨1, by decide⟩) + q ⟨2, by decide⟩) = (q ⟨2, by decide⟩ - q ⟨1, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨2, by decide⟩ ⟨1, by decide⟩ rfl)),
    d27 := ne_zero_of_eq (show (-(q ⟨1, by decide⟩) + q ⟨3, by decide⟩) = (q ⟨3, by decide⟩ - q ⟨1, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨3, by decide⟩ ⟨1, by decide⟩ rfl)),
    d28 := ne_zero_of_eq (show (-(q ⟨2, by decide⟩) + q ⟨3, by decide⟩) = (q ⟨3, by decide⟩ - q ⟨2, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨3, by decide⟩ ⟨2, by decide⟩ rfl)),
    d29 := ne_zero_of_eq (show (-((2 + q ⟨5, by decide⟩ - q ⟨4, by decide⟩)) + (2 + q ⟨6, by decide⟩ - q ⟨4, by decide⟩)) = (q ⟨6, by decide⟩ - q ⟨5, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨6, by decide⟩ ⟨5, by decide⟩ rfl)),
    d30 := ne_zero_of_eq (show (-(q ⟨4, by decide⟩) + q ⟨5, by decide⟩) = (q ⟨5, by decide⟩ - q ⟨4, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨5, by decide⟩ ⟨4, by decide⟩ rfl)),
    d31 := ne_zero_of_eq (show (-(q ⟨4, by decide⟩) + q ⟨6, by decide⟩) = (q ⟨6, by decide⟩ - q ⟨4, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨6, by decide⟩ ⟨4, by decide⟩ rfl)),
    d32 := ne_zero_of_eq (show (-(q ⟨5, by decide⟩) + q ⟨6, by decide⟩) = (q ⟨6, by decide⟩ - q ⟨5, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨6, by decide⟩ ⟨5, by decide⟩ rfl)),
    d33 := ne_zero_of_eq (show (-((q ⟨0, by decide⟩ - q ⟨4, by decide⟩)) + (q ⟨1, by decide⟩ - q ⟨4, by decide⟩)) = (q ⟨1, by decide⟩ - q ⟨0, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨1, by decide⟩ ⟨0, by decide⟩ rfl)),
    d34 := ne_zero_of_eq (show (-((q ⟨0, by decide⟩ - q ⟨4, by decide⟩)) + (q ⟨2, by decide⟩ - q ⟨4, by decide⟩)) = (q ⟨2, by decide⟩ - q ⟨0, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨2, by decide⟩ ⟨0, by decide⟩ rfl)),
    d35 := ne_zero_of_eq (show (-((q ⟨1, by decide⟩ - q ⟨4, by decide⟩)) + (q ⟨2, by decide⟩ - q ⟨4, by decide⟩)) = (q ⟨2, by decide⟩ - q ⟨1, by decide⟩) by ring) (fsub_ne_zero (qne hq ⟨2, by decide⟩ ⟨1, by decide⟩ rfl)) }

end

end LocalAlgebraRank.J4k.G44
