# Lean formalisation

A Lean 4 formalisation, with Mathlib, of the parts of the paper "The Alon-Tarsi constants of orders 11 to 16" that do
not depend on the block trace formula: the coefficients of determinant powers, the divisibility, the two bounds and
the reconstruction of the values from their residues. Lean and Mathlib are at version 4.34.0.

## Build

    lake exe cache get       # Mathlib build files
    lake build
    lake env lean Verify.lean

`Verify.lean` prints the definitions, the statements below and their axioms. Every proof is checked by the Lean
kernel, contains no `sorry` and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## What is formalised

| Paper | Lean | File (in `AlonTarsiConstants/`) |
|---|---|---|
| Definition of AT(n) (Section 1) | `alonTarsiConstant` | `Constant.lean` |
| Equation (2.1) | `detCoeff_eq_sum` | `DetCoeff.lean` |
| Lemma 2.1 (1) and (2) | `detCoeff_JsubI`, `detCoeff_J` | `Constant.lean` |
| Lemma 2.2 | `detCoeff_transport_cell` | `TransportRecursion.lean` |
| Lemma 2.3 | `factorialMin_eq` | `FactorialMin.lean` |
| Theorem 2.4 | `dvd_factorial_mul_detCoeff` | `Transport.lean` |
| Corollary 2.5 | `two_pow_mul_dvd_AT15`, `two_pow_mul_dvd_AT16`, `d16_dvd_AT16` (given `StonesWanless16`) | `Divisors.lean` |
| Brègman's theorem | `bregmanTheorem` | `Bregman.lean`, `Bounds.lean` |
| Lemma 2.6 | `abs_detCoeff_le_bregman`, `abs_AT_le_bregman`, `abs_AT_le_bregman_even` | `Bounds.lean` |
| Lemma 2.7 | `halfSizeLemma` | `HalfSize.lean` and the files it imports |
| Lemma 3.7 | `coeff_detA_detD_detX_pow` | `Jackson.lean` |
| L^e_n - L^o_n = n! (n-1)! AT(n) for even n | `alonTarsiEvenOdd_eq_AT` | `ReducedSquares.lean` |
| Corollary 5.1 | `reducedEvenOdd_eq`, `reducedEvenOdd_13_15_17` (given `AharoniLoebl`) | `ReducedSquares.lean` |
| Section 4.2: the residues determine the values | `reconstruction11` to `reconstruction14`, `reconstruction15_paper`, `reconstruction16` | `Reconstruction.lean` |
| Theorem 1.1 from the residues | `alonTarsiConstant_11_eq` to `alonTarsiConstant_14_eq`, `alonTarsiConstant_15_paper` (given `Berndsen15`), `alonTarsiConstant_16_paper` (given `StonesWanless16`) | `Bounds.lean`, `HalfSize.lean` |

Three results from the literature enter as named hypotheses: `StonesWanless16` (Stones and Wanless, Theorems 3.6 and
3.8, for the factors 5, 7, 11, 13 of AT(16)), `Berndsen15` (Berndsen, Theorem 2.25 for p = 13) and `AharoniLoebl`
(Aharoni and Loebl, Theorem 3.3). The residues of AT(n) computed by the program enter as the hypothesis
`HasResidues`: the formalisation proves that these residues determine the values of Table 1, not that the program
computes them. The block trace formula of Section 3 and the program are not formalised. `alonTarsiConstant_15_eq` is
a second route to AT(15) that uses all 15 fields and the bound of Lemma 2.6, without Berndsen's congruence.

## License

Apache 2.0, see `LICENSE` in this directory.
