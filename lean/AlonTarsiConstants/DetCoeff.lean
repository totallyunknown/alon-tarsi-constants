/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# Coefficients of determinant powers

Let `X = (x_ij)` be the generic `k × k` matrix, with entries the variables of
`MvPolynomial (Fin k × Fin k) ℤ` (`detX k = det X`). For a `k × k` matrix `M` of nonnegative integers and `r ≥ 0`,
`c_r(M)` (`detCoeff r M`) is the coefficient of the monomial `∏ x_ij ^ M_ij` in `det(X)^r`.

Mathlib's Leibniz formula is `det X = ∑_σ sgn σ ∏_j x_(σ j, j)`, so the permutation `σ` contributes the monomial with
exponent `permExp σ`, the permutation matrix with ones in the cells `(σ j, j)`. Expanding the `r` factors gives
equation (2.1) of the paper (`detCoeff_eq_sum`):

  `c_r(M) = ∑ sgn τ_1 ⋯ sgn τ_r`, over the `r`-tuples of permutations with `P_τ_1 + ⋯ + P_τ_r = M`.

Consequences proved here:
* `coeff_detX_pow_rowSum`: if a monomial has a nonzero coefficient in `det(X)^r`, all its row sums are `r`
  (`coeff_detX_pow_colSum`: likewise the column sums).
* `detCoeff_permRows`: permuting the rows of `M` by `π` multiplies `c_r(M)` by `(sgn π)^r`.
-/

namespace AlonTarsiConstants

open Finset MvPolynomial Equiv

variable {k : ℕ}

/-- `det X` for the generic `k × k` matrix `X = (x_ij)` over `ℤ`. -/
noncomputable def detX (k : ℕ) : MvPolynomial (Fin k × Fin k) ℤ :=
  (Matrix.mvPolynomialX (Fin k) (Fin k) ℤ).det

/-- The exponent vector of the monomial `∏ x_ij ^ M_ij`. -/
noncomputable def expOf (M : Matrix (Fin k) (Fin k) ℕ) : Fin k × Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun w => M w.1 w.2

@[simp] lemma expOf_apply (M : Matrix (Fin k) (Fin k) ℕ) (w : Fin k × Fin k) : expOf M w = M w.1 w.2 := rfl

/-- `c_r(M)`: the coefficient of `∏ x_ij ^ M_ij` in `det(X)^r`. -/
noncomputable def detCoeff (r : ℕ) (M : Matrix (Fin k) (Fin k) ℕ) : ℤ :=
  (detX k ^ r).coeff (expOf M)

/-- The exponent of the monomial `∏_j x_(σ j, j)` of a permutation: the permutation matrix of `σ`. -/
noncomputable def permExp (σ : Perm (Fin k)) : Fin k × Fin k →₀ ℕ := ∑ j, Finsupp.single (σ j, j) 1

lemma permExp_apply (σ : Perm (Fin k)) (a b : Fin k) : permExp σ (a, b) = if σ b = a then 1 else 0 := by
  classical
  simp only [permExp, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single b]
  · simp
  · intro j _ hj; simp [hj]
  · simp

/-- The sign of a permutation as an integer. -/
abbrev sgn (σ : Perm (Fin k)) : ℤ := ((Perm.sign σ : ℤˣ) : ℤ)

/-- Leibniz's formula: `det X = ∑_σ sgn σ x^(P_σ)`. -/
lemma detX_eq (k : ℕ) : detX k = ∑ σ : Perm (Fin k), monomial (permExp σ) (sgn σ) := by
  rw [detX, Matrix.det_apply]
  refine sum_congr rfl fun σ _ => ?_
  rw [permExp, monomial_sum_index, Units.smul_def, MvPolynomial.smul_eq_C_mul]
  rfl

/-- `det(X)^r = ∑_τ (∏_s sgn τ_s) x^(P_τ_1 + ⋯ + P_τ_r)`. -/
lemma detX_pow (k r : ℕ) : detX k ^ r = ∑ τ : Fin r → Perm (Fin k),
    monomial (∑ s, permExp (τ s)) (∏ s, sgn (τ s)) := by
  rw [detX_eq, Fintype.sum_pow]
  refine sum_congr rfl fun τ _ => ?_
  rw [monomial_sum_prod]

/-- The coefficient of `x^d` in `det(X)^r` is the signed number of `r`-tuples of permutations whose permutation
matrices sum to `d`. -/
lemma coeff_detX_pow (k r : ℕ) (d : Fin k × Fin k →₀ ℕ) :
    (detX k ^ r).coeff d =
      ∑ τ : Fin r → Perm (Fin k), if ∑ s, permExp (τ s) = d then ∏ s, sgn (τ s) else 0 := by
  classical
  rw [detX_pow, coeff_sum]
  refine sum_congr rfl fun τ _ => ?_
  rw [coeff_monomial]

/-- **Equation (2.1).** `c_r(M) = ∑ sgn τ_1 ⋯ sgn τ_r` over the `r`-tuples of permutations with
`P_τ_1 + ⋯ + P_τ_r = M`. -/
theorem detCoeff_eq_sum (r : ℕ) (M : Matrix (Fin k) (Fin k) ℕ) :
    detCoeff r M = ∑ τ : Fin r → Perm (Fin k),
      if ∑ s, permExp (τ s) = expOf M then ∏ s, sgn (τ s) else 0 :=
  coeff_detX_pow k r _

/-- The row sums of a sum of `r` permutation matrices are `r`. -/
lemma sum_permExp_rowSum {r : ℕ} (τ : Fin r → Perm (Fin k)) (i : Fin k) :
    ∑ j, (∑ s, permExp (τ s)) (i, j) = r := by
  classical
  simp only [Finsupp.finsetSum_apply, permExp_apply]
  rw [sum_comm]
  have : ∀ s, ∑ j, (if (τ s) j = i then 1 else 0 : ℕ) = 1 := fun s => by
    rw [Finset.sum_eq_single ((τ s).symm i)]
    · simp
    · intro j _ hj; rw [ite_eq_right]; intro h; exact hj (by rw [← h]; simp)
    · simp
  simp [this]

/-- The column sums of a sum of `r` permutation matrices are `r`. -/
lemma sum_permExp_colSum {r : ℕ} (τ : Fin r → Perm (Fin k)) (j : Fin k) :
    ∑ i, (∑ s, permExp (τ s)) (i, j) = r := by
  classical
  simp only [Finsupp.finsetSum_apply, permExp_apply]
  rw [sum_comm]
  simp

/-- A monomial with nonzero coefficient in `det(X)^r` has all row sums `r`. -/
lemma coeff_detX_pow_rowSum {r : ℕ} {d : Fin k × Fin k →₀ ℕ} (h : (detX k ^ r).coeff d ≠ 0) (i : Fin k) :
    ∑ j, d (i, j) = r := by
  rw [coeff_detX_pow] at h
  obtain ⟨τ, -, hτ⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases hd : ∑ s, permExp (τ s) = d
  · rw [← hd]; exact sum_permExp_rowSum τ i
  · exact absurd (ite_eq_right hd) hτ

/-- A monomial with nonzero coefficient in `det(X)^r` has all column sums `r`. -/
lemma coeff_detX_pow_colSum {r : ℕ} {d : Fin k × Fin k →₀ ℕ} (h : (detX k ^ r).coeff d ≠ 0) (j : Fin k) :
    ∑ i, d (i, j) = r := by
  rw [coeff_detX_pow] at h
  obtain ⟨τ, -, hτ⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases hd : ∑ s, permExp (τ s) = d
  · rw [← hd]; exact sum_permExp_colSum τ j
  · exact absurd (ite_eq_right hd) hτ

/-- The permutation matrix of `π σ` is that of `σ` with rows moved by `π`. -/
lemma permExp_mul (π σ : Perm (Fin k)) (a b : Fin k) : permExp (π * σ) (a, b) = permExp σ (π⁻¹ a, b) := by
  simp only [permExp_apply, Perm.mul_apply]
  congr 1
  exact propext ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩

/-- Permuting the rows: `c_r(M.submatrix π id) = (sgn π)^r c_r(M)`, where `(M.submatrix π id) i j = M (π i) j`. -/
theorem detCoeff_permRows (r : ℕ) (M : Matrix (Fin k) (Fin k) ℕ) (π : Perm (Fin k)) :
    detCoeff r (M.submatrix π id) = sgn π ^ r * detCoeff r M := by
  classical
  have key : detCoeff r M = sgn π ^ r * detCoeff r (M.submatrix π id) := by
    rw [detCoeff_eq_sum, detCoeff_eq_sum, mul_sum]
    let e : (Fin r → Perm (Fin k)) ≃ (Fin r → Perm (Fin k)) := Equiv.piCongrRight fun _ => Equiv.mulLeft π
    refine (Fintype.sum_equiv e.symm _ _ fun τ => ?_)
    have hτ : ∀ s, π * (e.symm τ) s = τ s := fun s => by simp [e]
    have hcond : (∑ s, permExp ((e.symm τ) s) = expOf (M.submatrix π id)) ↔ ∑ s, permExp (τ s) = expOf M := by
      constructor
      · intro h
        ext ⟨a, b⟩
        have := DFunLike.congr_fun h (π⁻¹ a, b)
        simp only [Finsupp.finsetSum_apply, expOf_apply, Matrix.submatrix_apply, id] at this ⊢
        refine Eq.trans ?_ (this.trans (by simp))
        refine sum_congr rfl fun s _ => ?_
        rw [← hτ s, permExp_mul]
      · intro h
        ext ⟨a, b⟩
        have := DFunLike.congr_fun h (π a, b)
        simp only [Finsupp.finsetSum_apply, expOf_apply, Matrix.submatrix_apply, id] at this ⊢
        refine Eq.trans ?_ this
        refine sum_congr rfl fun s _ => ?_
        rw [← hτ s, permExp_mul]; simp
    by_cases hc : ∑ s, permExp (τ s) = expOf M
    · rw [ite_eq_left hc, ite_eq_left (hcond.2 hc)]
      have hc : sgn π ^ r = ∏ _s : Fin r, sgn π := by simp
      rw [hc, ← prod_mul_distrib]
      refine prod_congr rfl fun s _ => ?_
      rw [← hτ s, sgn, Perm.sign_mul, Units.val_mul]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.1 h)), mul_zero]
  rw [key, ← mul_assoc, ← mul_pow]
  have : sgn π * sgn π = 1 := by rw [sgn, ← Units.val_mul, Int.units_mul_self, Units.val_one]
  rw [this, one_pow, one_mul]

/-- The permutation matrix of `σ π` is that of `σ` with columns moved by `π`. -/
lemma permExp_mul_right (σ π : Perm (Fin k)) (a c : Fin k) : permExp (σ * π) (a, c) = permExp σ (a, π c) := by
  simp only [permExp_apply, Perm.mul_apply]
  congr

/-- Permuting the columns: `c_r(M.submatrix id π) = (sgn π)^r c_r(M)`, where `(M.submatrix id π) i j = M i (π j)`. -/
theorem detCoeff_permCols (r : ℕ) (M : Matrix (Fin k) (Fin k) ℕ) (π : Perm (Fin k)) :
    detCoeff r (M.submatrix id π) = sgn π ^ r * detCoeff r M := by
  classical
  rw [detCoeff_eq_sum, detCoeff_eq_sum, mul_sum]
  let e : (Fin r → Perm (Fin k)) ≃ (Fin r → Perm (Fin k)) := Equiv.piCongrRight fun _ => Equiv.mulRight π
  refine (Fintype.sum_equiv e _ _ fun τ => ?_).symm
  have he : ∀ s, e τ s = τ s * π := fun s => rfl
  have hcond : (∑ s, permExp (e τ s) = expOf (M.submatrix id π)) ↔ ∑ s, permExp (τ s) = expOf M := by
    constructor
    · intro h
      ext ⟨a, b⟩
      have := DFunLike.congr_fun h (a, π⁻¹ b)
      simp only [Finsupp.finsetSum_apply, expOf_apply, Matrix.submatrix_apply, id, he, permExp_mul_right] at this ⊢
      simpa using this
    · intro h
      ext ⟨a, c⟩
      have := DFunLike.congr_fun h (a, π c)
      simp only [Finsupp.finsetSum_apply, expOf_apply, Matrix.submatrix_apply, id, he, permExp_mul_right] at this ⊢
      exact this
  by_cases hc : ∑ s, permExp (τ s) = expOf M
  · rw [ite_eq_left hc, ite_eq_left (hcond.2 hc)]
    have hc : sgn π ^ r = ∏ _s : Fin r, sgn π := by simp
    rw [hc, ← prod_mul_distrib]
    refine prod_congr rfl fun s _ => ?_
    rw [he, sgn, sgn, sgn, Perm.sign_mul, Units.val_mul, mul_comm]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.1 h)), mul_zero]

end AlonTarsiConstants
