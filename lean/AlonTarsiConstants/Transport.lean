/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiConstants.DetCoeff
import AlonTarsiConstants.Divided
import AlonTarsiConstants.FactorialMin

/-!
# p-adic divisibility of the coefficients (Theorem 2.4)

For a `k × k` matrix `M` of nonnegative integers, `r ≥ 0` and a prime `p`, `p^e` divides `M! c_r(M)` with
`e = ∑_{j=1}^k μ_p(r, j)` and `M! = ∏_{i,j} M_ij!` (`dvd_factorial_mul_detCoeff`). The statement holds for every
`M`: if a row or column sum differs from `r`, then `c_r(M) = 0`.

## Proof

The proof is the transport recursion of Lemma 2.2 at the cell `(0, 0)`, organised so that only divisibility is
tracked. Write the generic `(k+1) × (k+1)` matrix as `X = [[z, aᵀ], [b, Y]]`.

1. Substituting `z ↦ 1` and `a ↦ -a` (the algebra map `psi`) turns `det X` into
   `det [[1, -aᵀ], [b, Y]] = det(Y + b aᵀ)` (`psi_detX`, a row operation), and `det(Y + b aᵀ)` is `det` of the
   generic `k × k` matrix with each `y_ij` replaced by `y_ij + b_i a_j` (`sigma_detX`).
2. Every monomial of `det(X)^r` has row sum `r` in row `0`, so `z^(M_00)` is determined by the rest of the monomial.
   Hence the coefficient of `a^α b^β y^B` in `det(Y + b aᵀ)^r` is `(-1)^|α| c_r(M)` for the matrix `M` with row `0`
   equal to `(r - |α|, α)`, column `0` below the corner equal to `β` and lower block `B` (`coeff_psi_detX_pow`).
3. By induction, `p^e'` (with `e' = ∑_{j ≤ k} μ_p(r, j)`) divides `C! c_r(C)` for all `k × k` matrices `C`, that is,
   `Divided univ (p^e') (det(Y)^r)`. The substitution `y_ij ↦ y_ij + b_i a_j` keeps this divisibility for the
   factorials of the variables outside row `0` (`Divided.aeval`), because `(y + b a)^n / n!` has coefficients
   `1 / (m! (n-m)!)` at `y^m (b a)^(n-m)`, and `y`, `b` are outside row `0`.
4. Hence `p^e'` divides `β! B! (-1)^|α| c_r(M)`, and `p^(μ_p(r, k+1))` divides the factorials of row `0` of `M`,
   whose entries sum to `r` (`pow_factorialMin_dvd`). Since `M! = (row 0 factorials) β! B!`, `p^e` divides
   `M! c_r(M)`.
-/

namespace AlonTarsiConstants

open Finset MvPolynomial Equiv
open scoped Nat

variable {k : ℕ}

/-- The cells outside row `0`. -/
def lowerCells (k : ℕ) : Finset (Fin (k + 1) × Fin (k + 1)) := univ.filter fun w => w.1 ≠ 0

/-- The values of the substitution `psi`: `z ↦ 1`, `a_j ↦ -a_j`, all other variables fixed. -/
noncomputable def psiVal (k : ℕ) (w : Fin (k + 1) × Fin (k + 1)) : MvPolynomial (Fin (k + 1) × Fin (k + 1)) ℤ :=
  if w = (0, 0) then 1 else if w.1 = 0 then -X w else X w

/-- The substitution `z ↦ 1`, `a ↦ -a`. -/
noncomputable def psi (k : ℕ) :
    MvPolynomial (Fin (k + 1) × Fin (k + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin (k + 1) × Fin (k + 1)) ℤ :=
  aeval (psiVal k)

/-- The values of the substitution `sigma`: `y_ij ↦ y_ij + b_i a_j`, where `y_ij = x_(i+1, j+1)`,
`b_i = x_(i+1, 0)`, `a_j = x_(0, j+1)`. -/
noncomputable def sigmaVal (k : ℕ) (w : Fin k × Fin k) : MvPolynomial (Fin (k + 1) × Fin (k + 1)) ℤ :=
  X (w.1.succ, w.2.succ) + X (w.1.succ, 0) * X (0, w.2.succ)

/-- The substitution `y_ij ↦ y_ij + b_i a_j` from the `k × k` variables into the `(k+1) × (k+1)` variables. -/
noncomputable def sigma (k : ℕ) :
    MvPolynomial (Fin k × Fin k) ℤ →ₐ[ℤ] MvPolynomial (Fin (k + 1) × Fin (k + 1)) ℤ :=
  aeval (sigmaVal k)

/-- `det(Y + b aᵀ) = sigma(det Y)`. -/
lemma sigma_detX (k : ℕ) :
    sigma k (detX k) = (Matrix.of fun i j : Fin k => sigmaVal k (i, j)).det := by
  rw [detX, AlgHom.map_det]
  congr 1
  ext i j
  simp [sigma, Matrix.mvPolynomialX]

/-- `psi(det X) = det [[1, -aᵀ], [b, Y]] = det(Y + b aᵀ)`. -/
lemma psi_detX (k : ℕ) : psi k (detX (k + 1)) = (Matrix.of fun i j : Fin k => sigmaVal k (i, j)).det := by
  rw [detX, AlgHom.map_det]
  set A := (psi k).mapMatrix (Matrix.mvPolynomialX (Fin (k + 1)) (Fin (k + 1)) ℤ) with hA
  have hAij : ∀ i j, A i j = psiVal k (i, j) := fun i j => by
    simp [hA, psi, Matrix.mvPolynomialX]
  let c : Fin (k + 1) → MvPolynomial (Fin (k + 1) × Fin (k + 1)) ℤ := fun i => if i = 0 then 0 else X (i, 0)
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial (Fin (k + 1) × Fin (k + 1)) ℤ) :=
    Matrix.of fun i j => A i j - c i * A 0 j
  have hB0 : ∀ j, B 0 j = A 0 j := fun j => by simp [B, c]
  have hAB : A.det = B.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) fun i j => ?_
    rw [hB0]
    simp [B]
  rw [hAB, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hcol : ∀ i : Fin k, B i.succ 0 = 0 := fun i => by
    simp [B, c, hAij, psiVal, Fin.succ_ne_zero]
  simp only [hcol, mul_zero, zero_mul, sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul,
    Fin.succAbove_zero]
  have h00 : B 0 0 = 1 := by rw [hB0, hAij]; simp [psiVal]
  rw [h00, one_mul]
  congr 1
  ext i j
  simp [B, c, hAij, psiVal, Fin.succ_ne_zero, sigmaVal]

/-- The sign picked up by a variable under `psi`. -/
def psiSign (k : ℕ) (w : Fin (k + 1) × Fin (k + 1)) : ℤ := if w.1 = 0 ∧ w ≠ (0, 0) then -1 else 1

lemma psiVal_pow (D : Fin (k + 1) × Fin (k + 1) →₀ ℕ) (w : Fin (k + 1) × Fin (k + 1)) :
    psiVal k w ^ D w = C (psiSign k w ^ D w) * X w ^ (D.erase (0, 0) w) := by
  by_cases h0 : w = (0, 0)
  · subst h0; simp [psiVal, psiSign]
  · rw [Finsupp.erase_ne h0]
    by_cases h1 : w.1 = 0
    · have h2 : w.1 = 0 ∧ w ≠ (0, 0) := ⟨h1, h0⟩
      rw [show psiSign k w = -1 from ite_eq_left h2]
      simp only [psiVal, h0, h1, ite_true, ite_false]
      rw [neg_pow, map_pow, map_neg, map_one]
    · simp [psiVal, psiSign, h0, h1]

lemma prod_psiSign (D : Fin (k + 1) × Fin (k + 1) →₀ ℕ) :
    ∏ w, psiSign k w ^ D w = (-1) ^ (∑ j : Fin k, D (0, j.succ)) := by
  rw [Fintype.prod_prod_type, Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h1 : ∀ i : Fin k, ∏ j, psiSign k (i.succ, j) ^ D (i.succ, j) = 1 := fun i =>
    prod_eq_one fun j _ => by simp [psiSign, Fin.succ_ne_zero]
  simp only [h1, prod_const_one, mul_one]
  simp [psiSign, Fin.succ_ne_zero, prod_pow_eq_pow_sum]

/-- `psi` on a monomial: `psi(c x^D) = (-1)^(∑_j D_(0, j+1)) c x^D'`, where `D'` is `D` without the corner. -/
lemma psi_monomial (D : Fin (k + 1) × Fin (k + 1) →₀ ℕ) (c : ℤ) :
    psi k (monomial D c) = monomial (D.erase (0, 0)) (c * (-1) ^ (∑ j : Fin k, D (0, j.succ))) := by
  rw [psi, aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (by simp), monomial_eq,
    Finsupp.prod_fintype _ _ (by simp)]
  simp only [psiVal_pow, prod_mul_distrib, ← map_prod, prod_psiSign, map_mul]
  ring

/-- **Step 2.** If row `0` of `M` sums to `r`, the coefficient of `x^M'` (with `M'` equal to `M` without the
corner) in `psi(det(X)^r) = det(Y + b aᵀ)^r` is `(-1)^(r - M_00) c_r(M)`. -/
lemma coeff_psi_detX_pow {r : ℕ} (M : Fin (k + 1) × Fin (k + 1) →₀ ℕ) (hM : ∑ j, M (0, j) = r) :
    (psi k (detX (k + 1) ^ r)).coeff (M.erase (0, 0)) =
      (detX (k + 1) ^ r).coeff M * (-1) ^ (∑ j : Fin k, M (0, j.succ)) := by
  classical
  set f := detX (k + 1) ^ r
  conv_lhs => rw [f.as_sum, map_sum, coeff_sum]
  simp only [psi_monomial, coeff_monomial]
  rw [sum_eq_single M]
  · rw [ite_eq_left rfl]
  · intro D hD hDM
    rw [ite_eq_right]
    intro hE
    apply hDM
    have hrow := coeff_detX_pow_rowSum (Finsupp.mem_support_iff.1 hD) 0
    ext w
    by_cases hw : w = (0, 0)
    · subst hw
      rw [Fin.sum_univ_succ] at hrow hM
      have : ∀ j : Fin k, D (0, j.succ) = M (0, j.succ) := fun j => by
        have := DFunLike.congr_fun hE (0, j.succ)
        rwa [Finsupp.erase_ne (by simp [Fin.succ_ne_zero]), Finsupp.erase_ne (by simp [Fin.succ_ne_zero])] at this
      simp only [this] at hrow
      omega
    · have := DFunLike.congr_fun hE w
      rwa [Finsupp.erase_ne hw, Finsupp.erase_ne hw] at this
  · intro hM'
    rw [Finsupp.notMem_support_iff.1 hM']
    simp

/-- **Step 3.** `(y + b a)^n` has `S`-weighted coefficients divisible by `n!` when `y` and `b` lie outside row `0`. -/
lemma divided_sigmaVal_pow (w : Fin k × Fin k) (n : ℕ) :
    Divided (lowerCells k) (n ! : ℤ) (sigmaVal k w ^ n) := by
  classical
  rw [sigmaVal, add_pow]
  refine Divided.sum _ fun m hm => ?_
  have hm : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
  have hy : (w.1.succ, w.2.succ) ∈ lowerCells k := by simp [lowerCells, Fin.succ_ne_zero]
  have hb : (w.1.succ, (0 : Fin (k + 1))) ∈ lowerCells k := by simp [lowerCells, Fin.succ_ne_zero]
  have h1 := (Divided.X_pow hy m).mul ((Divided.X_pow hb (n - m)).mul
    (Divided.one_left (S := lowerCells k) (X ((0 : Fin (k + 1)), w.2.succ) ^ (n - m))))
  have h2 := h1.C_mul (n.choose m : ℤ)
  have e : X (w.1.succ, w.2.succ) ^ m * (X (w.1.succ, 0) * X (0, w.2.succ)) ^ (n - m) * (n.choose m : MvPolynomial _ ℤ)
        = C (n.choose m : ℤ) * (X (w.1.succ, w.2.succ) ^ m * (X (w.1.succ, 0) ^ (n - m) *
          X ((0 : Fin (k + 1)), w.2.succ) ^ (n - m))) := by
      rw [mul_pow, ← map_natCast (C : ℤ →+* MvPolynomial _ ℤ)]
      ring
  rw [e]
  refine h2.of_dvd ?_
  rw [mul_one, ← mul_assoc]
  exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hm).symm.dvd

/-- The product of `F w` over the cells of row `0`. -/
lemma prod_row_zero_mul_lower (F : Fin (k + 1) × Fin (k + 1) → ℤ) :
    ∏ w, F w = (∏ j, F (0, j)) * ∏ w ∈ lowerCells k, F w := by
  classical
  rw [← prod_filter_mul_prod_filter_not univ (fun w : Fin (k + 1) × Fin (k + 1) => w.1 = 0)]
  congr 1
  rw [prod_filter, Fintype.prod_prod_type, Fin.prod_univ_succ]
  simp [Fin.succ_ne_zero]

/-- The exponent `e = ∑_{j=1}^k μ_p(r, j)` of Theorem 2.4. -/
noncomputable def transportExp (p r k : ℕ) : ℕ := ∑ j ∈ range k, factorialMin p r (j + 1)

/-- **Theorem 2.4, polynomial form.** `p^e` divides `N! [x^N] det(X)^r` for every exponent `N`, where
`e = ∑_{j=1}^k μ_p(r, j)`. -/
theorem divided_detX_pow (p r : ℕ) : ∀ k : ℕ,
    Divided (univ : Finset (Fin k × Fin k)) ((p : ℤ) ^ transportExp p r k) (detX k ^ r)
  | 0 => by simpa [transportExp] using Divided.one_left (S := (univ : Finset (Fin 0 × Fin 0))) (detX 0 ^ r)
  | k + 1 => by
    classical
    have ih := divided_detX_pow p r k
    intro N
    set f := detX (k + 1) ^ r with hf
    by_cases hc : f.coeff N = 0
    · rw [hc, mul_zero]; exact dvd_zero _
    have hrow : ∑ j, N (0, j) = r := coeff_detX_pow_rowSum hc 0
    -- the substituted polynomial is `S`-divided by `p^e'`
    have hsig : Divided (lowerCells k) ((p : ℤ) ^ transportExp p r k) (psi k f) := by
      have e1 : psi k f = aeval (sigmaVal k) (detX k ^ r) := by
        rw [hf, map_pow, psi_detX, map_pow]
        congr 1
        exact (sigma_detX k).symm
      rw [e1]
      exact Divided.aeval ih (sigmaVal k) divided_sigmaVal_pow
    have h1 := hsig (N.erase (0, 0))
    rw [coeff_psi_detX_pow N hrow] at h1
    have hprod : ∏ w ∈ lowerCells k, (((N.erase (0, 0)) w)! : ℤ) = ∏ w ∈ lowerCells k, ((N w)! : ℤ) :=
      prod_congr rfl fun w hw => by
        have : w ≠ (0, 0) := fun h => by simp [lowerCells, h] at hw
        rw [Finsupp.erase_ne this]
    rw [hprod] at h1
    set s : ℤ := (-1) ^ (∑ j : Fin k, N (0, j.succ))
    have hs : s * s = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    have h1' : (p : ℤ) ^ transportExp p r k ∣ (∏ w ∈ lowerCells k, ((N w)! : ℤ)) * f.coeff N := by
      have := h1.mul_right s
      rwa [mul_assoc, mul_assoc, hs, mul_one] at this
    -- the row `0` factorials
    have h2 : (p : ℤ) ^ factorialMin p r (k + 1) ∣ ∏ j, ((N (0, j))! : ℤ) := by
      have := pow_factorialMin_dvd (p := p) (fun j => N (0, j)) hrow
      exact_mod_cast this
    rw [prod_row_zero_mul_lower, transportExp, sum_range_succ, pow_add, mul_assoc, mul_comm (_ ^ _)]
    exact mul_dvd_mul h2 h1'

/-- **Theorem 2.4.** Let `M` be a `k × k` matrix of nonnegative integers, `r ≥ 0` and `p` a prime. Then `p^e`
divides `M! c_r(M)`, where `M! = ∏_{i,j} M_ij!` and `e = ∑_{j=1}^k μ_p(r, j)`. (The paper assumes all row and
column sums equal to `r`; otherwise `c_r(M) = 0`.) -/
theorem dvd_factorial_mul_detCoeff (p r : ℕ) (M : Matrix (Fin k) (Fin k) ℕ) :
    (p : ℤ) ^ (∑ j ∈ range k, factorialMin p r (j + 1)) ∣ (∏ i, ∏ j, ((M i j)! : ℤ)) * detCoeff r M := by
  have := divided_detX_pow p r k (expOf M)
  rwa [Fintype.prod_prod_type] at this

end AlonTarsiConstants
