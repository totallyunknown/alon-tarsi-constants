/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiConstants.Invariance
import AlonTarsiConstants.CayleyCount

/-!
# Cayley's identity and the Fischer norm of `det^m`

Let `Ω = det(∂)` (`omega`), the operator `∑_σ sgn σ ∏_j ∂_(σ j, j)`. Multiplication by `det` is adjoint to `Ω` for
the Fischer pairing (`fis_mul_detC`). For `s ≥ 1`:

  `Ω det^s = s (s+1) ⋯ (s+n-1) det^(s-1)`  (Cayley's identity, `omega_detC_pow`).

Proof: `Ω det^s` is homogeneous of degree `n (s - 1)` and invariant under left multiplication by matrices of
determinant `1` (by the transpose property of the Fischer pairing and `det(T W) = det W`), so it is
`c det^(s-1)` (`eq_C_mul_detC_pow`). Comparing the coefficients of `x_11^(s-1) ⋯ x_nn^(s-1)` gives
`c = s (s+1) ⋯ (s+n-1)` (`cayley_count`).

Consequently `⟨det^m, det^m⟩ = ⟨det^(m-1), Ω det^m⟩ = ∏_{s=1}^m ∏_{i<n} (s+i)` (`fis_detC_pow`).
-/

namespace AlonTarsiConstants

open Finset MvPolynomial Matrix Equiv
open scoped Nat

variable {n : ℕ}

lemma detC_eq_map (n : ℕ) : detC n = MvPolynomial.map (Int.castRingHom ℂ) (detX n) := by
  rw [detC, detX, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.mvPolynomialX]

lemma coeff_detC_pow (n s : ℕ) (d : Fin n × Fin n →₀ ℕ) :
    ((detC n) ^ s).coeff d = (((detX n) ^ s).coeff d : ℂ) := by
  rw [detC_eq_map, ← map_pow, coeff_map]; rfl

lemma detC_eq_sum (n : ℕ) : detC n = ∑ σ : Perm (Fin n), monomial (permExp σ) (sgn σ : ℂ) := by
  rw [detC_eq_map, detX_eq, map_sum]
  simp [map_monomial]

/-- Iterated partial derivatives. -/
noncomputable def pderivList : List (Fin n × Fin n) → MatPoly n → MatPoly n
  | [], p => p
  | v :: l, p => pderivList l (pderiv v p)

lemma fis_mul_prod_X (l : List (Fin n × Fin n)) (q P : MatPoly n) :
    fis (q * (l.map X).prod) P = fis q (pderivList l P) := by
  induction l generalizing q P with
  | nil => simp [pderivList]
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons, mul_left_comm, fis_X_mul, ih]
    rfl

/-- Cayley's operator `Ω = det(∂)`. -/
noncomputable def omega (P : MatPoly n) : MatPoly n :=
  ∑ σ : Perm (Fin n), C (sgn σ : ℂ) * pderivList (List.ofFn fun i => (σ i, i)) P

lemma prod_X_ofFn (σ : Perm (Fin n)) :
    ((List.ofFn fun i => (σ i, i)).map X).prod = monomial (permExp σ) (1 : ℂ) := by
  rw [List.map_ofFn, List.prod_ofFn, permExp, monomial_sum_one]
  rfl

/-- **Adjointness**: `⟨q det, P⟩ = ⟨q, Ω P⟩`. -/
lemma fis_mul_detC (q P : MatPoly n) : fis (q * detC n) P = fis q (omega P) := by
  rw [detC_eq_sum, mul_sum, fis_sum_left, omega, fis_sum_right]
  refine sum_congr rfl fun σ _ => ?_
  have h : q * monomial (permExp σ) (sgn σ : ℂ) = C (sgn σ : ℂ) * (q * ((List.ofFn fun i => (σ i, i)).map X).prod) := by
    rw [prod_X_ofFn, ← mul_assoc, mul_comm (C _) q, mul_assoc, C_mul_monomial, mul_one]
  rw [h, fis_C_mul_left, fis_mul_prod_X, fis_C_mul_right]

/-! ## Homogeneity -/

lemma isHomogeneous_detC (n : ℕ) : (detC n).IsHomogeneous n := by
  rw [detC, det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have hp : (∏ i, Matrix.mvPolynomialX (Fin n) (Fin n) ℂ (σ i) i).IsHomogeneous n := by
    have := IsHomogeneous.prod (univ : Finset (Fin n)) (fun i => Matrix.mvPolynomialX (Fin n) (Fin n) ℂ (σ i) i)
      (fun _ => 1) (fun i _ => isHomogeneous_X ℂ _)
    simpa using this
  intro m hm
  apply hp
  intro h
  apply hm
  rw [Units.smul_def, coeff_smul, h, smul_zero]

lemma isHomogeneous_pderiv {P : MatPoly n} {d : ℕ} (h : P.IsHomogeneous d) (v : Fin n × Fin n) :
    (pderiv v P).IsHomogeneous (d - 1) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have hm' : P.coeff (m + Finsupp.single v 1) ≠ 0 := left_ne_zero_of_mul hm
  have := h hm'
  have h1 : Finsupp.weight 1 (Finsupp.single v 1) = 1 := by simp [Finsupp.weight_apply]
  rw [map_add, h1] at this
  omega

lemma isHomogeneous_pderivList (l : List (Fin n × Fin n)) {P : MatPoly n} {d : ℕ} (h : P.IsHomogeneous d) :
    (pderivList l P).IsHomogeneous (d - l.length) := by
  induction l generalizing P d with
  | nil => simpa [pderivList] using h
  | cons v l ih =>
    have := ih (isHomogeneous_pderiv h v)
    simp only [pderivList, List.length_cons]
    rwa [show d - (l.length + 1) = d - 1 - l.length by omega]

lemma isHomogeneous_omega {P : MatPoly n} {d : ℕ} (h : P.IsHomogeneous d) : (omega P).IsHomogeneous (d - n) := by
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have := (isHomogeneous_pderivList (List.ofFn fun i => (σ i, i)) h).C_mul (sgn σ : ℂ)
  simpa using this

/-! ## Invariance of `Ω det^s` and Cayley's identity -/

lemma leftMat_transpose (g : Matrix (Fin n) (Fin n) ℂ) : (fun u v => leftMat g v u) = leftMat gᵀ := by
  funext u v
  simp only [leftMat, transpose_apply]
  by_cases h : v.2 = u.2
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- `⟨p, q(g ·)⟩ = ⟨p(gᵀ ·), q⟩`. -/
lemma fis_leftMul (g : Matrix (Fin n) (Fin n) ℂ) (p q : MatPoly n) :
    fis p (leftMul g q) = fis (leftMul gᵀ p) q := by
  rw [fis_comm, leftMul, fis_lsubst, leftMat_transpose, fis_comm]; rfl

lemma leftMul_detC_pow (g : Matrix (Fin n) (Fin n) ℂ) (s : ℕ) :
    leftMul g (detC n ^ s) = C (g.det ^ s) * detC n ^ s := by
  rw [map_pow, leftMul_detC, mul_pow, map_pow]

lemma omega_invariant (s : ℕ) (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.det = 1) :
    leftMul T (omega (detC n ^ s)) = omega (detC n ^ s) := by
  refine eq_of_fis_monomial fun α => ?_
  rw [fis_leftMul, ← fis_mul_detC, ← fis_mul_detC]
  have h1 : leftMul Tᵀ (monomial α 1) * detC n = leftMul Tᵀ (monomial α 1 * detC n) := by
    rw [map_mul, leftMul_detC, det_transpose, hT, C_1, one_mul]
  rw [h1, ← fis_leftMul, leftMul_detC_pow, hT, one_pow, C_1, one_mul]

/-- **Cayley's identity** `Ω det^s = s (s+1) ⋯ (s+n-1) det^(s-1)` for `n, s ≥ 1`. -/
theorem omega_detC_pow (hn : 0 < n) (s : ℕ) (hs : 1 ≤ s) :
    omega (detC n ^ s) = C (∏ i ∈ range n, ((s + i : ℕ) : ℂ)) * detC n ^ (s - 1) := by
  set G := omega (detC n ^ s) with hG
  have hhom : G.IsHomogeneous (n * (s - 1)) := by
    have := isHomogeneous_omega ((isHomogeneous_detC n).pow s)
    rwa [show n * s - n = n * (s - 1) by rw [Nat.mul_sub_one]] at this
  have hinv : ∀ t : TransvectionStruct (Fin n) ℂ, leftMul t.toMatrix G = G := fun t =>
    omega_invariant s _ (det_transvection_of_ne _ _ t.hij t.c)
  have hGeq := eq_C_mul_detC_pow hn hhom hinv
  set Δ := (s - 1) • diagExp n
  -- the coefficient of `x^Δ`
  have hcoef : G.coeff Δ = ev 1 G := by
    conv_lhs => rw [hGeq]
    rw [coeff_C_mul, coeff_detC_pow, coeff_detX_pow_diag]; simp
  have hfis : (mfact Δ : ℂ) * G.coeff Δ = (mfact Δ : ℂ) * ∏ i ∈ range n, ((s + i : ℕ) : ℂ) := by
    have hD : monomial Δ (1 : ℂ) * detC n = ∑ σ : Perm (Fin n), C (sgn σ : ℂ) * monomial (Δ + permExp σ) 1 := by
      rw [detC_eq_sum, mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      rw [monomial_mul_monomial, one_mul, C_mul_monomial, mul_one]
    have hsum : fis (monomial Δ (1 : ℂ) * detC n) (detC n ^ s) =
        ((∑ σ : Perm (Fin n), sgn σ * (mfact ((s - 1) • diagExp n + permExp σ) : ℤ) *
          (detX n ^ s).coeff ((s - 1) • diagExp n + permExp σ) : ℤ) : ℂ) := by
      rw [hD, fis_sum_left]
      push_cast
      refine sum_congr rfl fun σ _ => ?_
      rw [fis_C_mul_left, fis_monomial, coeff_detC_pow]
      ring
    rw [cayley_count n s hs] at hsum
    rw [← mul_one (mfact Δ : ℂ), ← fis_monomial, hG, ← fis_mul_detC, hsum, mul_one]
    push_cast
    rfl
  have hc : ev 1 G = ∏ i ∈ range n, ((s + i : ℕ) : ℂ) := by
    rw [← hcoef]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (mfact_pos Δ).ne') hfis
  rw [← hc]
  exact hGeq

/-- **The Fischer norm of `det^m`**: `⟨det^m, det^m⟩ = ∏_{s=1}^m ∏_{i<n} (s+i)`. -/
theorem fis_detC_pow (hn : 0 < n) : ∀ m : ℕ,
    fis (detC n ^ m) (detC n ^ m) = ∏ s ∈ range m, ∏ i ∈ range n, ((s + 1 + i : ℕ) : ℂ)
  | 0 => by
    rw [pow_zero, ← C_1, C_apply, fis_monomial]; simp [mfact]
  | m + 1 => by
    rw [prod_range_succ, ← fis_detC_pow hn m]
    nth_rewrite 1 [pow_succ]
    rw [fis_mul_detC, omega_detC_pow hn (m + 1) (by omega), fis_C_mul_right, Nat.add_sub_cancel]
    ring

end AlonTarsiConstants
