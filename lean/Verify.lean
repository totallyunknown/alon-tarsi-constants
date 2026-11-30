/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiConstants

/-! Run `lake env lean Verify.lean`: prints the main statements, the definitions they rest on, and their axioms.
Every theorem below should depend only on `propext`, `Classical.choice` and `Quot.sound`. -/

-- The Alon-Tarsi constants of orders 11 to 16: definitions
#print AlonTarsiConstants.detCoeff
#print AlonTarsiConstants.fixedDiagEvenOdd
#print AlonTarsiConstants.alonTarsiConstant
#print AlonTarsiConstants.factorialMin
#print AlonTarsiConstants.factorialMinFormula
#print AlonTarsiConstants.HasResidues
#print AlonTarsiConstants.BregmanTheorem
#print AlonTarsiConstants.bregmanBound
#print AlonTarsiConstants.beta
#print AlonTarsiConstants.HalfSizeLemma
#print AlonTarsiConstants.HalfSizeBound
#print AlonTarsiConstants.Berndsen15
#print AlonTarsiConstants.StonesWanless16
#print AlonTarsiConstants.AharoniLoebl

-- Equation (2.1), Lemmas 2.1 to 2.3, Theorem 2.4, Corollary 2.5
#check @AlonTarsiConstants.detCoeff_eq_sum
#print axioms AlonTarsiConstants.detCoeff_eq_sum
#check @AlonTarsiConstants.detCoeff_JsubI
#print axioms AlonTarsiConstants.detCoeff_JsubI
#check @AlonTarsiConstants.detCoeff_J
#print axioms AlonTarsiConstants.detCoeff_J
#check @AlonTarsiConstants.detCoeff_transport_cell
#print axioms AlonTarsiConstants.detCoeff_transport_cell
#check @AlonTarsiConstants.factorialMin_eq
#print axioms AlonTarsiConstants.factorialMin_eq
#check @AlonTarsiConstants.dvd_factorial_mul_detCoeff
#print axioms AlonTarsiConstants.dvd_factorial_mul_detCoeff
#check @AlonTarsiConstants.two_pow_mul_dvd_AT15
#print axioms AlonTarsiConstants.two_pow_mul_dvd_AT15
#check @AlonTarsiConstants.two_pow_mul_dvd_AT16
#print axioms AlonTarsiConstants.two_pow_mul_dvd_AT16
#check @AlonTarsiConstants.d16_dvd_AT16
#print axioms AlonTarsiConstants.d16_dvd_AT16

-- Bregman's theorem, Lemma 2.6, Lemma 3.7, Corollary 5.1 (given Aharoni and Loebl)
#check @AlonTarsiConstants.Bregman.log_card_perms_le
#print axioms AlonTarsiConstants.Bregman.log_card_perms_le
#check @AlonTarsiConstants.bregmanTheorem
#print axioms AlonTarsiConstants.bregmanTheorem
#check @AlonTarsiConstants.abs_detCoeff_le_bregman
#print axioms AlonTarsiConstants.abs_detCoeff_le_bregman
#check @AlonTarsiConstants.abs_AT_le_bregman
#print axioms AlonTarsiConstants.abs_AT_le_bregman
#check @AlonTarsiConstants.abs_AT_le_bregman_even
#print axioms AlonTarsiConstants.abs_AT_le_bregman_even
#check @AlonTarsiConstants.coeff_detA_detD_detX_pow
#print axioms AlonTarsiConstants.coeff_detA_detD_detX_pow
#check @AlonTarsiConstants.alonTarsiEvenOdd_eq_AT
#print axioms AlonTarsiConstants.alonTarsiEvenOdd_eq_AT
#check @AlonTarsiConstants.reducedEvenOdd_eq
#print axioms AlonTarsiConstants.reducedEvenOdd_eq
#check @AlonTarsiConstants.reducedEvenOdd_13_15_17
#print axioms AlonTarsiConstants.reducedEvenOdd_13_15_17

-- Section 4: reconstruction from the residues, control residues, values of AT(11) to AT(16)
#print axioms AlonTarsiConstants.reconstruction11
#print axioms AlonTarsiConstants.reconstruction12
#print axioms AlonTarsiConstants.reconstruction13
#print axioms AlonTarsiConstants.reconstruction14
#print axioms AlonTarsiConstants.reconstruction15
#print axioms AlonTarsiConstants.reconstruction16
#print axioms AlonTarsiConstants.value11_control
#print axioms AlonTarsiConstants.value12_control
#print axioms AlonTarsiConstants.value13_control
#print axioms AlonTarsiConstants.value16_control
#check @AlonTarsiConstants.alonTarsiConstant_11_eq
#print axioms AlonTarsiConstants.alonTarsiConstant_11_eq
#print axioms AlonTarsiConstants.alonTarsiConstant_12_eq
#print axioms AlonTarsiConstants.alonTarsiConstant_13_eq
#print axioms AlonTarsiConstants.alonTarsiConstant_14_eq
#check @AlonTarsiConstants.alonTarsiConstant_15_eq
#print axioms AlonTarsiConstants.alonTarsiConstant_15_eq
#check @AlonTarsiConstants.alonTarsiConstant_16_of_halfSize
#print axioms AlonTarsiConstants.alonTarsiConstant_16_of_halfSize
#check @AlonTarsiConstants.reconstruction15_paper
#print axioms AlonTarsiConstants.reconstruction15_paper
#print axioms AlonTarsiConstants.value15_control
#check @AlonTarsiConstants.sq_AT15_le
#print axioms AlonTarsiConstants.sq_AT15_le

-- Lemma 2.7 (half-size bound), proved; its main steps
#check @AlonTarsiConstants.halfSizeLemma
#print axioms AlonTarsiConstants.halfSizeLemma
#check @AlonTarsiConstants.det_mul_rect
#print axioms AlonTarsiConstants.det_mul_rect
#check @AlonTarsiConstants.sq_detCoeff_le
#print axioms AlonTarsiConstants.sq_detCoeff_le
#check @AlonTarsiConstants.eq_C_mul_detC_pow
#print axioms AlonTarsiConstants.eq_C_mul_detC_pow
#check @AlonTarsiConstants.fis_detC_pow
#print axioms AlonTarsiConstants.fis_detC_pow
#check @AlonTarsiConstants.leftMul_transvection_of_SU
#print axioms AlonTarsiConstants.leftMul_transvection_of_SU
#check @AlonTarsiConstants.norm_fis_le
#print axioms AlonTarsiConstants.norm_fis_le
#check @AlonTarsiConstants.coeff_eq_avg
#print axioms AlonTarsiConstants.coeff_eq_avg
#check @AlonTarsiConstants.norm_Qsum_le
#print axioms AlonTarsiConstants.norm_Qsum_le
#check @AlonTarsiConstants.Qsum_le_beta
#print axioms AlonTarsiConstants.Qsum_le_beta

-- AT(15) and AT(16) as in the paper, with Lemma 2.7 proved
#check @AlonTarsiConstants.alonTarsiConstant_15_of_lemma
#print axioms AlonTarsiConstants.alonTarsiConstant_15_of_lemma
#check @AlonTarsiConstants.alonTarsiConstant_16_of_lemma
#print axioms AlonTarsiConstants.alonTarsiConstant_16_of_lemma
#check @AlonTarsiConstants.alonTarsiConstant_15_paper
#print axioms AlonTarsiConstants.alonTarsiConstant_15_paper
#check @AlonTarsiConstants.alonTarsiConstant_16_paper
#print axioms AlonTarsiConstants.alonTarsiConstant_16_paper

-- Permanents of unitary matrices: |per U| <= 1
#check @AlonTarsiConstants.norm_permanent_le_one
#print axioms AlonTarsiConstants.norm_permanent_le_one
#check @AlonTarsiConstants.norm_permanent_submatrix_le_one
#print axioms AlonTarsiConstants.norm_permanent_submatrix_le_one
