/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiConstants.Constant

/-!
# The diagonal blocks (Lemma 3.7)

For even `n = 2d` split the generic `n × n` matrix `X` into blocks of order `d`, with diagonal blocks `A` (rows and
columns `0, …, d-1`) and `D` (rows and columns `d, …, 2d-1`). Lemma 3.7 of the paper:

  `[x^(J_n)] det(A) det(D) det(X)^(n-1) = (d!)^2 c_(n-1)(J_n - I_n)` (`coeff_detA_detD_detX_pow`).

Proof: `det A det D = ∑_(σ,τ) sgn σ sgn τ x^(P_ρ)` with `ρ = σ ⊕ τ` (`detA_mul_detD`), so the coefficient is
`∑ sgn σ sgn τ c_(n-1)(J_n - P_ρ)`. Since `J_n - P_ρ` is `J_n - I_n` with rows permuted by `ρ`, Lemma
`detCoeff_permRows` gives `c_(n-1)(J_n - P_ρ) = (sgn ρ)^(n-1) c_(n-1)(J_n - I_n) = sgn σ sgn τ c_(n-1)(J_n - I_n)`, as
`n - 1` is odd, and each of the `(d!)^2` terms equals `c_(n-1)(J_n - I_n)`.
-/

namespace AlonTarsiConstants

open Finset MvPolynomial Equiv
open scoped Nat

variable {d : ℕ}

/-- The generic matrix of order `d + d`. -/
noncomputable abbrev genX (d : ℕ) := Matrix.mvPolynomialX (Fin (d + d)) (Fin (d + d)) ℤ

/-- The upper diagonal block `A` of the generic matrix. -/
noncomputable def blockA (d : ℕ) := (genX d).submatrix (Fin.castAdd d) (Fin.castAdd d)

/-- The lower diagonal block `D` of the generic matrix. -/
noncomputable def blockD (d : ℕ) := (genX d).submatrix (Fin.natAdd d) (Fin.natAdd d)

/-- The block permutation `σ ⊕ τ` of `Fin (d + d)`. -/
def blockPerm (σ τ : Perm (Fin d)) : Perm (Fin (d + d)) := finSumFinEquiv.permCongr (Perm.sumCongr σ τ)

@[simp] lemma blockPerm_castAdd (σ τ : Perm (Fin d)) (i : Fin d) :
    blockPerm σ τ (Fin.castAdd d i) = Fin.castAdd d (σ i) := by
  simp [blockPerm, Equiv.permCongr_apply]

@[simp] lemma blockPerm_natAdd (σ τ : Perm (Fin d)) (i : Fin d) :
    blockPerm σ τ (Fin.natAdd d i) = Fin.natAdd d (τ i) := by
  rw [blockPerm, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
  rfl

lemma sgn_blockPerm (σ τ : Perm (Fin d)) : sgn (blockPerm σ τ) = sgn σ * sgn τ := by
  simp [sgn, blockPerm, Perm.sign_permCongr, Perm.sign_sumCongr]

/-- `det A` by Leibniz. -/
lemma detBlockA (d : ℕ) : (blockA d).det =
    ∑ σ : Perm (Fin d), monomial (∑ i, Finsupp.single (Fin.castAdd d (σ i), Fin.castAdd d i) 1) (sgn σ) := by
  rw [blockA, Matrix.det_apply]
  refine sum_congr rfl fun σ _ => ?_
  rw [monomial_sum_index, Units.smul_def, MvPolynomial.smul_eq_C_mul]
  rfl

/-- `det D` by Leibniz. -/
lemma detBlockD (d : ℕ) : (blockD d).det =
    ∑ σ : Perm (Fin d), monomial (∑ i, Finsupp.single (Fin.natAdd d (σ i), Fin.natAdd d i) 1) (sgn σ) := by
  rw [blockD, Matrix.det_apply]
  refine sum_congr rfl fun σ _ => ?_
  rw [monomial_sum_index, Units.smul_def, MvPolynomial.smul_eq_C_mul]
  rfl

/-- `det A det D = ∑_(σ,τ) sgn σ sgn τ x^(P_(σ ⊕ τ))`. -/
lemma detA_mul_detD (d : ℕ) : (blockA d).det * (blockD d).det =
    ∑ σ : Perm (Fin d), ∑ τ : Perm (Fin d), monomial (permExp (blockPerm σ τ)) (sgn σ * sgn τ) := by
  rw [detBlockA, detBlockD, sum_mul_sum]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
  rw [monomial_mul_monomial, permExp, Fin.sum_univ_add]
  simp only [blockPerm_castAdd, blockPerm_natAdd]

/-- `J_n - P_ρ` is `J_n - I_n` with the rows permuted by `ρ⁻¹`. -/
lemma expOf_JsubI_submatrix (ρ : Perm (Fin (d + d))) :
    expOf ((JsubI (d + d)).submatrix ⇑ρ⁻¹ id) = expOf (allOnes (d + d)) - permExp ρ := by
  ext ⟨a, b⟩
  simp only [expOf_apply, Matrix.submatrix_apply, id, JsubI, allOnes, Matrix.of_apply, Finsupp.tsub_apply,
    permExp_apply]
  by_cases h : ρ b = a
  · subst h; simp
  · have : ρ.symm a ≠ b := fun h' => h (by rw [← h']; simp)
    simp [h, this]

/-- **Lemma 3.7.** For `n = 2d` with `d ≥ 1`, `[x^(J_n)] det(A) det(D) det(X)^(n-1) = (d!)^2 c_(n-1)(J_n - I_n)`. -/
theorem coeff_detA_detD_detX_pow (hd : 1 ≤ d) :
    ((blockA d).det * (blockD d).det * detX (d + d) ^ (d + d - 1)).coeff (expOf (allOnes (d + d))) =
      (d ! : ℤ) ^ 2 * detCoeff (d + d - 1) (JsubI (d + d)) := by
  classical
  rw [detA_mul_detD, sum_mul, coeff_sum]
  simp_rw [sum_mul, coeff_sum, coeff_monomial_mul']
  have hle : ∀ ρ : Perm (Fin (d + d)), permExp ρ ≤ expOf (allOnes (d + d)) := fun ρ ⟨a, b⟩ => by
    simp only [permExp_apply, expOf_apply, allOnes, Matrix.of_apply]; split_ifs <;> omega
  have hterm : ∀ σ τ : Perm (Fin d), sgn σ * sgn τ *
      (detX (d + d) ^ (d + d - 1)).coeff (expOf (allOnes (d + d)) - permExp (blockPerm σ τ)) =
        detCoeff (d + d - 1) (JsubI (d + d)) := fun σ τ => by
    rw [← expOf_JsubI_submatrix, ← detCoeff, detCoeff_permRows, ← sgn_blockPerm]
    have hinv : sgn (blockPerm σ τ)⁻¹ = sgn (blockPerm σ τ) := by simp [sgn]
    rw [hinv, ← mul_assoc, ← pow_succ', show d + d - 1 + 1 = 2 * d by omega, pow_mul]
    have : sgn (blockPerm σ τ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (Perm.sign (blockPerm σ τ)) with h | h <;> simp [sgn, h]
    rw [this, one_pow, one_mul]
  simp only [hle, ite_true, hterm, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  ring

end AlonTarsiConstants
