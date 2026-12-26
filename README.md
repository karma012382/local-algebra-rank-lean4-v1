# local-algebra-rank-lean4 (v1.0.1)

Bilinear rank of the local algebras

    J_{s,k} = K[X, ε] / (X^s, ε², X^k ε),   dim J_{s,k} = n = s + k,
    basis 1, X, ..., X^{s-1}, ε, εX, ..., εX^{k-1},

proved in Lean 4 (v4.37.1) without Mathlib and without any axiom.

**Author:** KΛRMA Research (KARMA082@proton.me), 2026-12-26.
**License:** MIT (see `LICENSE`).

## Main results (Lean 4, no axioms)

`K` is any field in the sense of the class `Field'` (commutative ring laws, a zero test,
inverses of nonzero elements, `1 ≠ 0`; no restriction on characteristic or size).
`R_K(A)` is the bilinear rank: the least `r` with `xy = Σ_{t<r} u_t(x) v_t(y) w_t`.
All statements below are theorems of `LocalAlgebraRank/PublicTheorem.lean`, about definitions
written out in that same file; `STATEMENTS.txt` holds their exact text. The table follows the
order of `PublicTheorem.lean` (the same order as `STATEMENTS.txt` and the index of `PROOFS.md`).

| Theorem | Statement |
|---|---|
| `j2_lower` | every field, `s ≥ 3`: `R_K(J_{s,2}) ≥ 2(s+2)` |
| `j2_upper` | `s ≥ 3` and `K` has `2s − 5` distinct elements: `R_K(J_{s,2}) ≤ 2(s+2)` |
| `j2_exact` | under the same hypothesis: `R_K(J_{s,2}) = 2(s+2)` |
| `j2_exact_s3` | every field: `R_K(J_{3,2}) = 10` |
| `j42_upper13` | `R_{F_2}(J_{4,2}) ≤ 13` (explicit 13-term decomposition) |
| `j42_no12` | there is no 12-term decomposition of `J_{4,2}` over `F_2` |
| `j42_f2_lower` | `R_{F_2}(J_{4,2}) ≥ 13` |
| `j42_f2_exact_13` | `R_{F_2}(J_{4,2}) = 13 = 2n + 1` |
| `lemma3` | placement lemma (elementary commutative form of the `2n` criterion of Lysikov): for a commutative local algebra of dimension `N` with maximal ideal of dimension `d`, `r = d + N`, `r + 1 ≤ 2N`: no `r`-term decomposition but an `(r+1)`-term one gives a placement |
| `j43_lower_14` | every field: `R_K(J_{4,3}) ≥ 14` |
| `j43_upper_char_ne2` | `2 ≠ 0` in `K` and 5 distinct elements: `R_K(J_{4,3}) ≤ 14` |
| `j43_exact_14` | under the same hypotheses: `R_K(J_{4,3}) = 14` |
| `j44_lower_16` | every field: `R_K(J_{4,4}) ≥ 16` |
| `j44_upper_char_ne2` | `2 ≠ 0` in `K` and 7 distinct elements: `R_K(J_{4,4}) ≤ 16` |
| `j44_exact_16` | under the same hypotheses: `R_K(J_{4,4}) = 16` |
| `j43_char2_sq_collapse` | `2 = 0` in `K`: `(a2 X² + a3 X³ + c0 ε + c1 εX + c2 εX²)² = 0` in `J_{4,3}` |
| `j44_char2_sq_collapse` | `2 = 0` in `K`: `(a2 X² + a3 X³ + c0 ε + c1 εX + c2 εX² + c3 εX³)² = 0` in `J_{4,4}` |
| `mulJK_comm` | the product of `J_{s,k}` is commutative |
| `mulJK_assoc` | the product is associative when `k ≤ s` |
| `mulJK_one` | `1 = e_0` is a two-sided unit when `1 ≤ s` |
| `mulJK_two` | `J_{s,2}` is the case `k = 2` of `J_{s,k}` (same table, by definition) |
| `j_peel_s` | `k ≤ s`, `1 ≤ s`: `R(J_{s+1,k}) ≤ r` implies `2 ≤ r` and `R(J_{s,k}) ≤ r − 2` |
| `j_peel_k` | `k + 1 ≤ s`: `R(J_{s,k+1}) ≤ r` implies `2 ≤ r` and `R(J_{s,k}) ≤ r − 2` |
| `j_excess_mono` | Theorem M: for `1 ≤ k₀ ≤ s₀ ≤ s`, `k₀ ≤ k ≤ s`, the excess `R(J_{s,k}) − 2(s+k)` is at least the excess of `J_{s₀,k₀}` |
| `jsk_lower_all_fields` | every field, `2 ≤ k ≤ s`, `3 ≤ s`: `R_K(J_{s,k}) ≥ 2(s+k)` |
| `jsk_lower_as` | every field, `1 ≤ k ≤ s`: `R_K(J_{s,k}) ≥ 2(s+k) − 1` |
| `j22_f5_exact_7` | `R_{F_5}(J_{2,2}) = 7 = 2n − 1` |
| `j22_ge8_fails_F5` | the bound `R(J_{2,2}) ≥ 8` is false over `F_5` |
| `f2_j33_no12` | there is no 12-term decomposition of `J_{3,3}` over `F_2` |
| `f2_j33_lower` | `R_{F_2}(J_{3,3}) ≥ 13` |
| `f2_below_threshold_all` | over `F_2`, for all `2 ≤ k ≤ s` with `s + k ≥ 6`: `R_{F_2}(J_{s,k}) ≥ 2(s+k) + 1` |
| `f4_j33_exact_12` | `R_{F_4}(J_{3,3}) = 12 = 2n` |
| `peel_s_needs_pos` | `j_peel_s` is false without `1 ≤ s` (`J_{1,0} = F_2` has rank 1) |
| `two_ne_zero_F5` | `2 ≠ 0` in `F_5` |
| `two_ne_zero_F7` | `2 ≠ 0` in `F_7` |
| `j43_exact_F5` | `R_{F_5}(J_{4,3}) = 14` (the hypotheses of `j43_exact_14` are satisfiable) |
| `j44_exact_F7` | `R_{F_7}(J_{4,4}) = 16` (the hypotheses of `j44_exact_16` are satisfiable) |

`F_2`, `F_4`, `F_5`, `F_7` are defined in the public file (`F_2`, `F_4` by addition and
multiplication tables, `F_5`, `F_7` as `Fin p` modulo `p`), with their field laws proved.

### Hypotheses that matter

1. `lemma3` assumes `d + N = r` (stated as the hypothesis `hdr`), besides `r + 1 ≤ N + N`.
2. The `F_2` no-placement proofs (`j42_no12`, `f2_j33_no12`) check one certificate per pair
   `(a, b)` of positions of the unit; there are `189` pairs with `1 ∈ span{a, b}`. Each
   certificate list has `96` entries: the `95` classes of pairs under the swap
   `(a, b) ↔ (b, a)` plus one duplicate class, `(0,1)` and `(1,0)`, which are both listed.
3. The definitions used by the public statements are counted as measured by
   `tools/Statements.lean`: `71 definitions` = `def 67` + `inductive 4` (this counts the
   auxiliary definitions Lean generates for pattern matching and structural recursion, such
   as `F2.add.match_1` and `fsum._f`, and the class `Field'` and the structure `CAlg` among
   the inductive types).
4. `j_peel_s` needs `1 ≤ s` (counterexample `peel_s_needs_pos`); `mulJK_assoc` needs `k ≤ s`
   (for `k = s + 1 ≥ 3` the table is not associative; `check/integer_check.py` row A).
5. `jsk_lower_all_fields` needs `3 ≤ s`: the bound fails for `(s, k) = (2, 2)` since
   `R_{F_5}(J_{2,2}) = 7` (`j22_f5_exact_7`, `j22_ge8_fails_F5`). In characteristic ≠ 2,
   `J_{2,2} ≅ K[u, v]/(uv, u² + v²)` with `u = X + ε`, `v = X − ε`.

## Relation to the literature

- **Notation.** The notation `J_{k₀,k}` for these maps is due to Pullagurla [Pu]; we write
  `J_{s,k}`. [Pu] reports three upper bounds over `F_3`, in the notation of [Pu]:
  `J_{2,2} ≤ 7`, `J_{2,3} ≤ 11`, `J_{3,3} ≤ 13`. In [Pu], `J_{k₀,k}` (`k₀ ≤ k`) is the residue of
  `A_lo B_lo` modulo `x^{k₀}` together with the cross term modulo `x^k`; here `J_{s,k}` is the
  same map with `(k₀, k) = (s, k)` but `k ≤ s`, so the two ranges meet only at `k₀ = k`: [Pu]'s
  `J_{2,2}`, `J_{3,3}` are the algebras `J_{2,2}`, `J_{3,3}` of this package, while [Pu]'s
  `J_{2,3} ≤ 11` (`k₀ = 2 < k = 3`) is outside its range `k ≤ s`.
- **Automated lower bounds over small fields.** Chengu Wang [Wa] gives automated lower bounds
  for bilinear complexity over finite fields (`F_2`, `F_3`; for example `R_{F_2}(⟨3,3,3⟩) ≥ 20`)
  and lists `R_{F_2}(F_2[X]/(X^5)) = 11` (due to Covanov [Co], [Wa, Table 6]); the algebras
  `J_{s,k}` do not appear in [Wa].
- **Group algebras and short polynomial products over `F_2` (`Scientist42`).** Scientist42 [S42]
  (December 3, 2026) reports Lean 4 proofs (standard axioms) and solver bounds for small
  truncated polynomial products and group algebras over `F_2` and `F_3`, including
  `R_{F_2}(F_2[V_4]) = 8` (Lean 4), `R_{F_2}(F_2[X]/(X^6)) = 14`, `R_{F_2}(F_2[X]/(X^7)) = 18`,
  and the solver lower bound `R_{F_2}(F_2[C_4 × C_2]) ≥ 20`. Under the characteristic-2 change
  of basis `X = g + 1`, `ε = h + 1`, one has `F_2[V_4] ≅ J_{2,2}` and
  `F_2[C_4 × C_2] ≅ J_{4,4}`. In particular, `R_{F_2}(J_{2,2}) = 8` was already proved in Lean 4
  by [S42], and combining [S42]'s solver lower bound `≥ 20` with Pokhriyal's upper bound `≤ 20`
  [Po, Table V] yields `R_{F_2}(J_{4,4}) = 20` (not formalized in Lean here).
- **`F_2` upper bounds.** Pokhriyal [Po, Table V] lists heuristic upper bounds over `F_2`:
  `J_{3,2} ≤ 10`, `J_{4,2} ≤ 13`, `J_{4,3} ≤ 16`, `J_{4,4} ≤ 20`, with no lower bounds and
  no optimality claim. For `R_{F_2}(J_{4,2}) = 13`, the contribution here is the lower bound
  `≥ 13`, hence the exact value; the consequence that the hypothesis `|K| ≥ 2s − 5` of
  `j2_upper` is sharp at `s = 4` (`|K| = 3` gives `12`, `|K| = 2` gives `13`); and an
  axiom-free Lean 4 proof.
- **Lower bound `2(s+k)`.** The classification of algebras of minimal rank by Bläser
  [Bl02, Thm 10; Bl03, Thm 1; Bl05, Thm 1] implies `R(J_{s,k}) ≥ 2(s+k)` for `s ≥ 3`,
  `k ≥ 2` (under the field hypotheses stated there). This package proves the bound
  self-contained, for every field `Field'`, in Mathlib-free axiom-free Lean 4, without using
  that classification.
- **Peeling.** That a nilpotent ideal can be peeled off at a cost of two terms per dimension
  is the general principle of Alder and Strassen [AS, Lemma 2]; see also
  [BCS, Prop. 17.20]. Peeling the `ε`-block (`k` dimensions) from `J_{s,k}` leaves
  `T_s = K[X]/(X^s)`, so `R(J_{s,k}) ≥ R(T_s) + 2k`. Over `F_2`, published lower bounds
  `R_{F_2}(T_5) = 11` ([Co], [Wa, Table 6]) and `R_{F_2}(T_6) = 14`, `R_{F_2}(T_7) = 18` ([S42])
  therefore already imply `R_{F_2}(J_{s,k}) ≥ 2(s+k) + 1` for all `s ≥ 5` (and stronger bounds
  for `s ≥ 6`, `s ≥ 7`, as well as `2(s+k) + 4` for `s, k ≥ 4` from [S42]'s `F_2[C_4 × C_2] ≥ 20`).
  Among the `F_2` lower bounds proved in this package, the three cells not implied by those
  earlier `T_s` or group-algebra results are `J_{4,2} ≥ 13` (hence `R_{F_2}(J_{4,2}) = 13`),
  `J_{3,3} ≥ 13`, and `J_{4,3} ≥ 15` (one peeling step from either). Theorem M (`j_excess_mono`)
  and `f2_below_threshold_all` package two-direction peeling and the infinite `F_2` family as a
  self-contained, Mathlib-free, axiom-free Lean 4 formalization.
- **Placements.** The `2n` placement criterion is due to Lysikov [Ly]; `lemma3` is an
  elementary commutative form of the direction used here. The algebras `J_{s,k}` do not
  appear in [Ly].
- **Thresholds in the size of the field.** For univariate polynomial multiplication and
  related problems, the rank depends on the size of the field (Winograd [Wi77, Wi79, Wi80],
  de Groote [dG78, dG83]); Spiizer [Sp, Thm D.5, Cor. D.7] gives thresholds for complete
  products. Those results concern univariate or complete polynomial multiplication, not
  `J_{s,k}`; the threshold `|K| ≥ 2s − 5` of `j2_upper` is of the same nature.
- **Limits of this comparison.** The final (paywalled) journal versions of the cited papers
  were not read; the citations refer to the theorem numbers given.

## Not mechanized in this package; open boundaries

Only the Lean 4 theorems above are main results of this package. The following are **not
mechanized in this Lean 4 package** (they come from a separate exhaustive integer
computation, not included): `R_{F_3}(J_{4,3}) = 15`, `R_{F_3}(J_{5,2}) = 15`,
`R_{F_4}(J_{4,3}) ≥ 15`, `R_{F_3}(J_{4,4}) ≥ 18`.

Open or not formalized in this package:

- `R_{F_2}(J_{3,3})`: Lean proves `≥ 13`; an exact value over `F_2` is not formalized here.
- `R_{F_2}(J_{2,2})`: under `X = g + 1`, `ε = h + 1` in characteristic 2, `J_{2,2} ≅ F_2[V_4]`;
  Scientist42 [S42] proved `R_{F_2}(F_2[V_4]) = 8` in Lean 4 (standard axioms). Not formalized here.
- Characteristic 2: `J_{4,4} ≅ F_2[C_4 × C_2]` has solver lower bound `≥ 20` in [S42] and upper
  bound `≤ 20` in [Po, Table V] (neither formalized in Lean here); for arbitrary characteristic-2
  fields, `j43_char2_sq_collapse` and `j44_char2_sq_collapse` only show that the configuration
  used for the characteristic `≠ 2` upper bounds degenerates.

## How to verify

Requirements: [elan](https://github.com/leanprover/elan) (the file `lean-toolchain` selects
Lean 4.37.1), Python 3.8 or later, about 9 GB of free memory for `nanoda`. Then, in this folder:

    python verify.py               # all checks; ends with BAD=0 and EXIT=0
    python verify.py --force-fail  # plants faults one at a time; ends with EXIT=1

(`python3` where `python` is not Python 3.) `verify.py` prints ASCII only and needs no
`-X utf8` on Windows. It runs, in order: file
and toolchain checks; `SHA256SUMS.txt`; a text hygiene check of every file (UTF-8 without byte
order mark, one line-ending style, no control or invisible characters, ASCII file names); a
static check of the Lean sources (no `sorry`, `axiom`, `native_decide`, `unsafe`, ...; imports only inside the
package); the integer checker `check/integer_check.py` (`CHECKS=11,024`, `BAD=0`,
`FloatOps=0`); a serial `lake build` (one module at a time, `autoImplicit=false`,
`warningAsError=true`); `#print axioms` for all 37 public theorems; the direct axiom scan
`tools/AxiomScan.lean` over all `5,590` declarations (`3,611` theorems) of the 86 modules:
0 axioms; the statement lock `tools/Statements.lean` against `STATEMENTS.txt`; an export with
`leanexport`; `leanchecker --from-export`; and `nanoda` with `permitted_axioms []`
(`6,597` declarations checked). `leanexport`, `leanchecker` and `nanoda_bin` ship with the
Lean 4.37.1 toolchain used here; if one is missing, `verify.py` prints an explicit `WARN` line
(the environment variables `LEANEXPORT`, `LEANCHECKER`, `NANODA` may point to them).

On a 12-core workstation with 64 GB RAM a run from a fresh copy takes
about 15 minutes: build about 7 minutes, `leanchecker` about 5 minutes, `nanoda` about
2 minutes (peak memory of one process about 8.7 GB, in `nanoda`).

## Files

- `LocalAlgebraRank/PublicTheorem.lean` — public definitions and main theorems (read this).
- `LocalAlgebraRank/` — the development: `Foundations` (rings, sums, linear algebra,
  arithmetic tactics), `MatrixKit`, `ReindexKit`, `NilPeel`, `TightPlusOne`, `PencilKit`,
  `CyclicKit` (general tools), `Js2` (`J_{s,2}`, placement lemma, `F_2` certificates),
  `J4k` (`J_{4,3}`, `J_{4,4}`), `Jsk` (`J_{s,k}`, Theorem M, `F_2` family, small fields).
- `STATEMENTS.txt` — exact text of the 37 public statements and the 71 definitions they use.
- `tools/AxiomScan.lean`, `tools/Statements.lean` — the scan and the statement printer.
- `check/integer_check.py` — independent exact-integer checks; `check/*.json` — explicit
  `F_5` 14-term and `F_7` 16-term decompositions of `J_{4,3}` and `J_{4,4}`.
- `PROOFS.md` — proof outlines. `SHA256SUMS.txt` — file hashes. `verify.py` — the checker.
- `CITATION.cff` — citation metadata.

## References

- [AS] A. Alder, V. Strassen, Theoret. Comput. Sci. 15 (1981), Lemma 2.
- [BCS] P. Bürgisser, M. Clausen, M. A. Shokrollahi, *Algebraic Complexity Theory*,
  Springer, 1997, Prop. 17.20.
- [Bl02] M. Bläser, CCC 2002, Thm 10. [Bl03] M. Bläser, STACS 2003, Thm 1.
  [Bl05] M. Bläser, SIAM J. Comput. (2004/05), Thm 1.
- [Co] S. Covanov, `R_{F_2}(F_2[X]/(X^5)) = 11`, as cited in [Wa, Table 6].
- [dG78], [dG83] H. F. de Groote, 1978, 1983.
- [Ly] V. Lysikov, Discrete Math. Appl. 22 (2012); arXiv:1206.5501.
- [Po] Pokhriyal, arXiv:2612.34217 (December 2026), Table V.
- [Pu] Pullagurla, Zenodo, doi:10.5281/zenodo.24578155 (November 2026).
- [S42] Scientist42, *Certified Bilinear Rank Bounds and Multiplication Schemes for Small
  Polynomial Products, Matrices, and Tensors over F2 and F3*, Zenodo,
  doi:10.5281/zenodo.24774918 (December 2026);
  https://github.com/scientist42-lab/f2-short-product-schemes.
- [Sp] Spiizer, arXiv:2611.23622 (November 2026), Thm D.5, Cor. D.7.
- [Wa] Chengu Wang, *Automated Lower Bounds for Bilinear Complexity over Finite Fields*,
  arXiv:2603.07280 (2026).
- [Wi77], [Wi79], [Wi80] S. Winograd, 1977, 1979, 1980.
