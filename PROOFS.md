# Proof outlines

KΛRMA Research (KARMA082@proton.me), 2026-12-26. Lean 4.37.1, no Mathlib, no axioms.

Notation: `J_{s,k} = K[X, ε]/(X^s, ε², X^k ε)`, `n = s + k`, basis index `t < s` is `X^t`,
index `s + t` (`t < k`) is `εX^t`. `R(A)` is the bilinear rank. The excess is
`e(s, k) = R(J_{s,k}) − 2(s + k)`.

## Index of the 37 public theorems

In the order of `LocalAlgebraRank/PublicTheorem.lean` (the same order as the table of
`README.md` and as `STATEMENTS.txt`), with the section of this file that outlines the proof.

| Theorem | Section |
|---|---|
| `j2_lower` | 1 |
| `j2_upper` | 2 |
| `j2_exact` | 2 |
| `j2_exact_s3` | 2 |
| `j42_upper13` | 3 |
| `j42_no12` | 3 |
| `j42_f2_lower` | 3 |
| `j42_f2_exact_13` | 3 |
| `lemma3` | 4 |
| `j43_lower_14` | 5 |
| `j43_upper_char_ne2` | 5 |
| `j43_exact_14` | 5 |
| `j44_lower_16` | 5 |
| `j44_upper_char_ne2` | 5 |
| `j44_exact_16` | 5 |
| `j43_char2_sq_collapse` | 5 |
| `j44_char2_sq_collapse` | 5 |
| `mulJK_comm` | 6 |
| `mulJK_assoc` | 6 |
| `mulJK_one` | 6 |
| `mulJK_two` | 6 |
| `j_peel_s` | 7 |
| `j_peel_k` | 7 |
| `j_excess_mono` | 7 |
| `jsk_lower_all_fields` | 8 |
| `jsk_lower_as` | 8 |
| `j22_f5_exact_7` | 8 |
| `j22_ge8_fails_F5` | 8 |
| `f2_j33_no12` | 9 |
| `f2_j33_lower` | 9 |
| `f2_below_threshold_all` | 9 |
| `f4_j33_exact_12` | 9 |
| `peel_s_needs_pos` | 7 |
| `two_ne_zero_F5` | 5 |
| `two_ne_zero_F7` | 5 |
| `j43_exact_F5` | 5 |
| `j44_exact_F7` | 5 |

## 0. The public file

`LocalAlgebraRank/PublicTheorem.lean` has three sections.

1. **Definitions**, written from scratch: the class `Field'`; numerals; `fsum`, `dot`; the
   tables `jprodK`, `jcoefK`, `jTK` and the product `mulJK K s k` of `J_{s,k}` (and the
   separate table `jprod`, `jcoef`, `jT`, `mulJ` of `J_{s,2}`); `BilinRankLE`,
   `ExactBilinRank`; the notions of the placement lemma (`bilT`, `Decomp`, `mv`, `Assoc`,
   `UnitE`, `CAlg`, `Plc`); the elements `w43`, `w44`, `oneJ`; the fields `F2`, `F4`
   (tables), `F5`, `F7` (`Fin p` modulo `p`) with their laws.
2. **Bridge.** The development in the other modules states its theorems for its own copies of
   the same definitions. Section 2 converts a public field to an internal one
   (`toJs2`/`ofJs2`, field by field), proves that the public and internal sums, products and
   ranks agree (`fsum_js2`, `mulJK_js2`, `rankJK_js2`, ...), and transports ranks along field
   isomorphisms (`FieldIso`, `rankJK_iso`) to move the statements about the internal finite
   fields to the public `F2`, `F4`, `F5`.
3. **Main theorems**, each a short call into the development.

`tools/Statements.lean` follows the definitions used by the 37 public statements (values of
definitions, constructors of inductive types; not proofs) and finds `71 definitions`,
`def 67` and `inductive 4`, all in the public file (`outside=0`). The count includes the
auxiliary definitions Lean generates (`match_1`, `casesOn`, `_f`); the four inductive types
are `F2`, `F4`, the class `Field'` and the structure `CAlg`.

## 1. `R_K(J_{s,2}) ≥ 2(s+2)` for every field, `s ≥ 3` (`j2_lower`)

*Base `R(J_{3,2}) ≥ 10`.* Suppose `xy = Σ_{t<9} u_t(x) v_t(y) w_t` in
`J_{3,2}` (basis `1, X, X², ε, Xε`, maximal ideal `m` of dimension 4).

1. Choose 4 terms whose `u_t` are a dual basis of `m` (elements `α_i ∈ m`) together with a
   unit `p` killed by these `u_t`; among the other terms choose 5 whose `v_t` are a dual basis
   (elements `β_l`). Since `4 + 5 = 9`, every term is in one of the two groups.
2. Evaluating the decomposition gives two-term relations
   `α_i β_l = v_{σ1 i}(β_l) w_{σ1 i} + u_{σ2 l}(α_i) w_{σ2 l}` and
   `p β_l = u_{σ2 l}(p) w_{σ2 l}`.
3. Take `Y = β_{l0}` with nonzero constant term. Multiplying by `p^{-1}` and `Y^{-1}` turns
   the relations into `x̃ ṽ ∈ span{x̃, 1, ṽ}` for `x̃ = p^{-1} α_i ∈ m`, `ṽ = Y^{-1} β_l`.
4. A short case analysis in `J_{3,2}` ("no M-pair") forces `x̃_1 ṽ_3 = x̃_3 ṽ_1`; since the
   `x̃` span `m`, this kills two coordinates of every `ṽ`, while the `ṽ` span `J_{3,2}`:
   contradiction. Hence `R ≥ 10`.

*Peeling.* The quotient `J_{s+1,2} → J_{s,2}` killing `X^s` preserves products, is
surjective, and its kernel `span{X^s}` is an ideal with square 0; then
`R(J_{s+1,2}) ≥ R(J_{s,2}) + 2` (`NilPeel.peel_nil`). Induction on `s` gives `2(s+2)`.

## 2. `R_K(J_{s,2}) ≤ 2(s+2)` if `K` has `2s − 5` distinct elements

Theorems: `j2_upper`, `j2_exact`, `j2_exact_s3`.

Write `s = m + 3`. From the `2s − 5` given elements remove `0` (or, if `0` is not among them,
the first one): `2m` distinct nonzero points remain. The decomposition has
`7 + 2 + 1 + 2m = 2(s+2)` terms: seven terms built from the coordinates of `1, X, X², ε, εX`,
two corner terms pairing `X^{s−1}` with `1`, one term `X^{s−2} ⊗ X^{s−2}` (the point at
infinity), and one term `f_t ⊗ f_t ⊗ L_t` per point `t`, where `f_t` evaluates the `X`-part at
`t` and the outputs `L_t` are interpolation polynomials for `Π_t (X − t)`. The identities are
proved in Lean for a general field (`Js2.Upper`, `Js2.Interp`); `check/integer_check.py`
row H recomputes the construction over nine fields. With `j2_lower` this gives `j2_exact`. For
`s = 3` there are no points, so `R(J_{3,2}) = 10` over every field (`j2_exact_s3`).

## 3. `R_{F_2}(J_{4,2}) = 13`

Theorems: `j42_upper13`, `j42_no12`, `j42_f2_lower`, `j42_f2_exact_13`.

*Upper bound.* An explicit 13-term decomposition (`w13u`, `w13v`, `w13w`), checked on all
`6³` coordinates by kernel computation.

*Lower bound.* By `j2_lower` there is no 11-term decomposition. Suppose there were a
12-term one. `J_{4,2}` is commutative local (`N = 6`, `d = 5`, `r = 11 = d + N`,
`r + 1 = 12 ≤ 2N`), so `lemma3` gives a placement with the unit at positions `(k0, l0)`.
Over `F_2` the vectors are encoded as 6-bit masks (a kernel-checked bridge `enc`, products and
sums on all `64²` pairs). A placement fixes a pair `(a, b) = (z'_{k0}, z''_{l0})` with
`1 ∈ span{a, b}`; there are `189` such pairs. For each pair a certificate (a list of
elimination steps with witness functionals, closed by branching of depth one) is checked by
`decide +kernel`, and a coverage check confirms that every one of the 189 pairs, up to the
swap `(a, b) ↔ (b, a)`, has a certificate. The list has `96` entries: `95` swap classes and
one duplicate class (`(0,1)` and `(1,0)` are both listed). No `native_decide` is used.

The hypothesis `|K| ≥ 2s − 5` of `j2_upper` is therefore sharp at `s = 4`: `F_3` has 3
elements and gives `12`, `F_2` has 2 and gives `13`.

## 4. The placement lemma (`lemma3`)

Hypotheses: `A = (K^N, bilT T)` with `CAlg T e θ E` (associative, commutative, unit `e`,
residue map `θ`, units are exactly the `x` with `θ(x) ≠ 0`, columns of `E` a basis of
`m = ker θ`, `dim m = d`); `d + N = r`; `r + 1 ≤ N + N`; no `r`-term decomposition; an
`(r + 1)`-term decomposition `(u, v, w)`. Conclusion `Plc T e`: bases `U`, `V` of `A` with
`U_{k0} = V_{l0} = e`, and vectors `Z1_k`, `Z2_l` with `U_k V_l ∈ span{Z1_k, Z2_l}`.

The proof avoids matroid partition: a selection lemma (`core_sel`) picks dual bases of the
`u_t` on `m` and of the remaining `v_t`, an exchange step uses the hypothesis that there is no
`r`-term decomposition, dual bases give the vectors `U`, `V`, and multiplying by inverses of
units puts `e` into both bases.

## 5. `J_{4,3}` and `J_{4,4}`

Theorems: `j43_lower_14`, `j43_upper_char_ne2`, `j43_exact_14`, `j44_lower_16`,
`j44_upper_char_ne2`, `j44_exact_16`, `j43_char2_sq_collapse`, `j44_char2_sq_collapse`,
`two_ne_zero_F5`, `two_ne_zero_F7`, `j43_exact_F5`, `j44_exact_F7`.

*Lower bounds, every field.* `J_{4,4}/(εX³) = J_{4,3}` and `J_{4,3}/(εX²) = J_{4,2}`; each
quotient map drops the last basis vector, preserves products, and has a square-zero kernel.
Peeling twice from `R(J_{4,2}) ≥ 12` gives `14` and `16`.

*Upper bounds.* `config_rank`: a placement (bases `U`, `V` with
`U_i V_j ∈ span{Z1_i, Z2_j}` for all `i, j`) yields `R ≤ 2n`. The placements used are
polynomial in parameters `q_0, ..., q_4` (for `J_{4,3}`) or `q_0, ..., q_6` (for `J_{4,4}`);
the nonvanishing conditions needed follow from `2 ≠ 0` and the distinctness of the `q_i`,
hence the hypotheses `2 ≠ 0` and "`5` (resp. `7`) distinct elements". Each of the `7²`
(resp. `8²`) pair identities and each basis identity is proved by the ring normalizer.
`two_ne_zero_F5` and `two_ne_zero_F7` check `2 ≠ 0` in `F_5` and `F_7`; `j43_exact_F5` and
`j44_exact_F7` instantiate `q_i = i`; `check/witness_*.json` are these
two decompositions written out, and `check/integer_check.py` checks them on all coordinates.

*Characteristic 2.* `(a2 X² + a3 X³ + c0 ε + ...)²` has only cross terms, all with
coefficient `2`, and `X⁴ = 0`; so in characteristic 2 these elements square to 0, and the
configuration above degenerates (`j43_char2_sq_collapse`, `j44_char2_sq_collapse`). This
does not decide whether some other placement exists.

## 6. The algebra `J_{s,k}`

Theorems: `mulJK_comm`, `mulJK_assoc`, `mulJK_one`, `mulJK_two`.

`jprodK` agrees with the monomial model (`ε` exponent and `X` exponent add; `ε² = 0`,
`X^s = 0`, `X^k ε = 0`). Commutativity holds for all `s, k`. For `k ≤ s` the model is the
algebra `K[X, ε]/(X^s, ε², X^k ε)` and the product is associative; for `k = s + 1 ≥ 3`,
`X^{s−1}(Xε) = εX^s ≠ 0` but `(X^{s−1} X) ε = 0`. The unit needs `1 ≤ s`. For `k = 2` the
table is the table of `J_{s,2}` by definition (`mulJK_two` is `rfl`).

## 7. Theorem M

Theorems: `j_peel_s`, `j_peel_k`, `j_excess_mono`, `peel_s_needs_pos`.

`peel_at`: if a basis vector `c` satisfies `T(c, ·), T(·, c) ∈ span{c}` and `c² = 0`, then
`R(T) ≥ R(T') + 2` for the quotient `T'` by `span{c}`.

- `s`-direction (`j_peel_s`): kill `c = X^s` in `J_{s+1,k}` and renumber. This needs
  `εX^s = 0`, i.e. `k ≤ s`, and `1 ≤ s`: for `s = k = 0`, `J_{1,0} = K` has rank 1 and the
  conclusion `2 ≤ r` fails (`peel_s_needs_pos`).
- `k`-direction (`j_peel_k`): kill the last basis vector `c = εX^k` of `J_{s,k+1}`; this
  needs `k + 1 ≤ s`.
- `j_excess_mono`: lower `k` first, `(s, k) → (s, k₀)`, then `s`, `(s, k₀) → (s₀, k₀)`; each
  of the `(s − s₀) + (k − k₀)` steps costs 2.

## 8. Every field

Theorems: `jsk_lower_all_fields`, `jsk_lower_as`, `j22_f5_exact_7`, `j22_ge8_fails_F5`.

- From the base `R(J_{3,2}) ≥ 10` (Section 1) and Theorem M: `R(J_{s,k}) ≥ 2(s+k)` for
  `2 ≤ k ≤ s`, `3 ≤ s`.
- From the base `J_{1,0} = K` (`R ≥ 1`), one `k`-step to `J_{1,1}` (`R ≥ 3`), and Theorem M:
  `R(J_{s,k}) ≥ 2(s+k) − 1` for `1 ≤ k ≤ s`.
- `3 ≤ s` cannot be dropped: an explicit 7-term decomposition of `J_{2,2}` over `F_5`
  (`w7u`, `w7v`, `w7w`, kernel-checked) and `jsk_lower_as` give `R_{F_5}(J_{2,2}) = 7 < 8`
  (`j22_f5_exact_7`, `j22_ge8_fails_F5`).

## 9. `F_2` below the threshold

Theorems: `f2_j33_no12`, `f2_j33_lower`, `f2_below_threshold_all`, `f4_j33_exact_12`.

- `R_{F_2}(J_{3,3}) ≥ 13`: as in Section 3, with `J_{3,3}` (`N = 6`, `d = 5`): no 11 terms
  (every field), a 12-term decomposition would give a placement, and `96` certificates
  (`95` swap classes plus the duplicate `(0,1)`/`(1,0)`) for the `189` pairs exclude it.
- `f2_below_threshold_all`: for `2 ≤ k ≤ s` with `s + k ≥ 6`, the cell `(s, k)` dominates
  `(4, 2)` (if `k = 2`) or `(3, 3)` (if `k ≥ 3`), both of excess `1` over `F_2`; Theorem M
  carries the excess to `(s, k)`.
- `f4_j33_exact_12`: an explicit 12-term decomposition over `F_4` (`w12u`, `w12v`, `w12w`,
  kernel-checked) and the bound `2n` for every field; so characteristic 2 alone does not
  force `2n + 1`.

## 10. Checks and measured numbers

| Check | Result |
|---|---|
| text hygiene | every file: UTF-8 without byte order mark, one line-ending style, no control or invisible characters, ASCII file names |
| static check | 86 modules, no `sorry`/`axiom`/`native_decide`/`unsafe`/`partial`/`opaque`/..., imports only inside the package |
| `#print axioms` | all 37 public theorems: "does not depend on any axioms" |
| `tools/AxiomScan.lean` | 86 modules, `5,590` declarations (`3,611` theorems), 54 compiler auxiliaries (`_unsafe_rec`) left out, `6,511` constants reached, 0 axioms |
| `tools/Statements.lean` | 37 theorems, `71 definitions` (`def 67`, `inductive 4`), all in the public file |
| `leanexport` | the 406 declarations used by no other declaration of the package; every package declaration is in the export; no axiom entries (three opaque constants of Lean's core library, `Lean.Macro.MethodsRefPointed`, `Lean.Syntax.getHeadInfo?`, `Lean.Syntax.getTailPos?`, reached only from the expansion functions of the tactic macros) |
| `leanchecker --from-export` | Lean default kernel accepts the solution |
| `nanoda`, `permitted_axioms []` | `6,597` declarations checked with no errors |
| `check/integer_check.py` | `CHECKS=11,403`, `BAD=0`, `FloatOps=0` |

Rows of `check/integer_check.py` (exact integer arithmetic, standard library only):
A tables of `J_{s,k}` (`1 ≤ s ≤ 9`, `0 ≤ k ≤ s`) against the monomial model, commutativity,
unit, associativity, non-associativity for `k = s + 1`; B the quotient maps of Theorem M and
six cells violating its hypotheses; C the chains of Theorem M (825 tuples); D the reductions
of Sections 8 and 9 (`s < 70`); E a search without certificates that re-finds that none of the
`189` pairs admits a placement, for `J_{4,2}` and `J_{3,3}` over `F_2` (control: `J_{3,2}` has an
open pair); F the certificate lists in the Lean sources (`96` entries each, `95` classes, the
duplicate `(0,1)`/`(1,0)`, covering all 189 pairs); G the witnesses (`F_2` 13 terms,
`F_4` 12, `F_5` 7, `F_2` 1, `F_5` 14, `F_7` 16) and that the Lean lists are the ones checked;
H the construction of Section 2 over `F_2`, `F_3`, `F_4`, `F_5`, `F_7`, `F_8`, `F_9`, `F_16`
and `Q` (38 cells with `|K| ≥ 2s − 5`); I the squares of `w43`, `w44` over `F_2`, `F_4`;
J field laws.
