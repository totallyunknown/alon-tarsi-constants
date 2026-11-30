/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiConstants.Transport

/-!
# The transport recursion (Lemma 2.2)

Let `M` be a `(k+1) × (k+1)` matrix of nonnegative integers whose row `0` sums to `r`. Delete row `0` and column `0`
and call the remaining block `B`; let `α` be row `0` without the corner and `β` column `0` without the corner, and
`e = r - M_00`. Lemma 2.2 of the paper at the cell `(0, 0)`:

  `c_r(M) = (-1)^e ∑_T (∏_(i,j) binom(B_ij + T_ij, T_ij)) c_r(B + T)`,

the sum over the `k × k` matrices `T` of nonnegative integers with row sums `β` and column sums `α`
(`detCoeff_transport`). The general cell `(u, v)` reduces to this one by permuting rows and columns, which
multiplies `c_r` by a sign (`detCoeff_permRows`); this is not needed for Theorem 2.4.

## Proof

By `coeff_psi_detX_pow`, `(-1)^e c_r(M)` is the coefficient of `a^α b^β y^B` in `det(Y + b aᵀ)^r`, which is
`sigma(det(Y)^r) = ∑_C c_r(C) ∏_(i,j) (y_ij + b_i a_j)^(C_ij)`. By the binomial theorem
(`coeff_prod_sigmaVal_pow`) the coefficient of `a^α b^β y^B` in `∏ (y_ij + b_i a_j)^(C_ij)` is
`∏ binom(C_ij, B_ij)` if `C = B + T` for a matrix `T` with row sums `β` and column sums `α`, and `0` otherwise.
-/

namespace AlonTarsiConstants

open Finset MvPolynomial
open scoped Nat

variable {k : ℕ}

/-- The variable `y_ij = x_(i+1, j+1)`. -/
def yIdx (w : Fin k × Fin k) : Fin (k + 1) × Fin (k + 1) := (w.1.succ, w.2.succ)
/-- The variable `b_i = x_(i+1, 0)`. -/
def bIdx (w : Fin k × Fin k) : Fin (k + 1) × Fin (k + 1) := (w.1.succ, 0)
/-- The variable `a_j = x_(0, j+1)`. -/
def aIdx (w : Fin k × Fin k) : Fin (k + 1) × Fin (k + 1) := (0, w.2.succ)

/-- The exponent of the monomial `y^P (b a)^(C - P)` in the expansion of `∏ (y_w + b_w a_w)^(C_w)`. -/
noncomputable def expandExp (C P : Fin k × Fin k → ℕ) : Fin (k + 1) × Fin (k + 1) →₀ ℕ :=
  ∑ w, (Finsupp.single (yIdx w) (P w) + Finsupp.single (bIdx w) (C w - P w) +
    Finsupp.single (aIdx w) (C w - P w))

/-- The binomial theorem for `(y + b a)^n`. -/
lemma sigmaVal_pow (w : Fin k × Fin k) (n : ℕ) :
    sigmaVal k w ^ n = ∑ t ∈ range (n + 1), monomial (Finsupp.single (yIdx w) t +
      Finsupp.single (bIdx w) (n - t) + Finsupp.single (aIdx w) (n - t)) (n.choose t : ℤ) := by
  rw [sigmaVal, add_pow]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
    monomial_mul_monomial, ← C_eq_coe_nat, C_apply, monomial_mul_monomial]
  simp only [one_mul, add_zero]
  rw [add_assoc]
  rfl

/-- The coefficients of `∏_w (y_w + b_w a_w)^(C_w)`. -/
lemma coeff_prod_sigmaVal_pow (C : Fin k × Fin k → ℕ) (N : Fin (k + 1) × Fin (k + 1) →₀ ℕ) :
    (∏ w, sigmaVal k w ^ C w).coeff N = ∑ P ∈ Fintype.piFinset (fun w => range (C w + 1)),
      if expandExp C P = N then ∏ w, ((C w).choose (P w) : ℤ) else 0 := by
  classical
  simp_rw [sigmaVal_pow]
  rw [prod_univ_sum, coeff_sum]
  refine sum_congr rfl fun P _ => ?_
  rw [← monomial_sum_prod, coeff_monomial]
  rfl

lemma expandExp_y (C P : Fin k × Fin k → ℕ) (w : Fin k × Fin k) : expandExp C P (yIdx w) = P w := by
  classical
  simp only [expandExp, Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply, yIdx, bIdx, aIdx,
    Prod.mk.injEq, Fin.succ_inj, and_false, ite_false, add_zero, (Fin.succ_ne_zero _).symm,
    false_and]
  rw [sum_eq_single w]
  · simp
  · intro w' _ hw; rw [ite_eq_right]; intro h; exact hw (Prod.ext h.1 h.2)
  · simp

lemma expandExp_b (C P : Fin k × Fin k → ℕ) (i : Fin k) :
    expandExp C P (i.succ, 0) = ∑ j, (C (i, j) - P (i, j)) := by
  classical
  simp only [expandExp, Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply, yIdx, bIdx, aIdx,
    Prod.mk.injEq, Fin.succ_inj, Fin.succ_ne_zero, and_false, ite_false, add_zero, zero_add, and_true,
    (Fin.succ_ne_zero _).symm]
  rw [Fintype.sum_prod_type, sum_eq_single i]
  · simp
  · intro i' _ hi; simp [hi]
  · simp

lemma expandExp_a (C P : Fin k × Fin k → ℕ) (j : Fin k) :
    expandExp C P (0, j.succ) = ∑ i, (C (i, j) - P (i, j)) := by
  classical
  simp only [expandExp, Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.single_apply, yIdx, bIdx, aIdx,
    Prod.mk.injEq, Fin.succ_inj, Fin.succ_ne_zero, and_false, ite_false, add_zero, zero_add, true_and,
    (Fin.succ_ne_zero _).symm, false_and]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single j]
  · simp
  · intro j' _ hj; rw [ite_eq_right]; intro h; exact absurd h (by simpa [eq_comm] using hj)
  · simp

lemma expandExp_zero (C P : Fin k × Fin k → ℕ) : expandExp C P (0, 0) = 0 := by
  classical
  simp [expandExp, Finsupp.finsetSum_apply, yIdx, bIdx, aIdx, (Fin.succ_ne_zero _).symm]

/-- Two exponents on `Fin (k+1) × Fin (k+1)` agree if they agree at the corner, on row `0`, on column `0` and on
the lower block. -/
lemma finsupp_ext_blocks {D E : Fin (k + 1) × Fin (k + 1) →₀ ℕ} (h00 : D (0, 0) = E (0, 0))
    (ha : ∀ j : Fin k, D (0, j.succ) = E (0, j.succ)) (hb : ∀ i : Fin k, D (i.succ, 0) = E (i.succ, 0))
    (hy : ∀ i j : Fin k, D (i.succ, j.succ) = E (i.succ, j.succ)) : D = E := by
  ext ⟨a, b⟩
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · exact h00
  · exact ha j
  · exact hb i
  · exact hy i j

/-- The coefficients of `sigma(g) = g(y + b aᵀ)`. -/
lemma coeff_aeval_sigmaVal (g : MvPolynomial (Fin k × Fin k) ℤ) (N : Fin (k + 1) × Fin (k + 1) →₀ ℕ) :
    (aeval (sigmaVal k) g).coeff N = ∑ C ∈ g.support, g.coeff C * (∏ w, sigmaVal k w ^ C w).coeff N := by
  conv_lhs => rw [g.as_sum]
  rw [map_sum, coeff_sum]
  refine sum_congr rfl fun C _ => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (by simp), coeff_C_mul]

/-- The lower block `B` of `M` as a function on cells. -/
def lowerBlock (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ) (w : Fin k × Fin k) : ℕ := M w.1.succ w.2.succ

/-- The condition that `C = B + T` for a matrix `T` with row sums `β` (column `0` of `M`) and column sums `α`
(row `0` of `M`). -/
def TransportCond (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ) (C : Fin k × Fin k → ℕ) : Prop :=
  (∀ w, lowerBlock M w ≤ C w) ∧ (∀ i, ∑ j, (C (i, j) - lowerBlock M (i, j)) = M i.succ 0) ∧
    ∀ j, ∑ i, (C (i, j) - lowerBlock M (i, j)) = M 0 j.succ

instance (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ) (C : Fin k × Fin k → ℕ) : Decidable (TransportCond M C) := by
  unfold TransportCond; infer_instance

/-- The coefficient of `a^α b^β y^B` in `∏_w (y_w + b_w a_w)^(C_w)` is `∏ binom(C_w, B_w)` if `C = B + T` with
`T` a transport from `β` to `α`, and `0` otherwise. -/
lemma coeff_prod_sigmaVal_pow_erase (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ) (C : Fin k × Fin k → ℕ) :
    (∏ w, sigmaVal k w ^ C w).coeff ((expOf M).erase (0, 0)) =
      if TransportCond M C then ∏ w, ((C w).choose (lowerBlock M w) : ℤ) else 0 := by
  classical
  rw [coeff_prod_sigmaVal_pow]
  have hy : ∀ P, expandExp C P = (expOf M).erase (0, 0) → P = lowerBlock M := fun P h => funext fun w => by
    have := DFunLike.congr_fun h (yIdx w)
    rwa [expandExp_y, Finsupp.erase_ne (by simp [yIdx, Fin.succ_ne_zero])] at this
  by_cases hc : TransportCond M C
  · rw [ite_eq_left hc, sum_eq_single (lowerBlock M)]
    · rw [ite_eq_left]
      refine finsupp_ext_blocks ?_ (fun j => ?_) (fun i => ?_) (fun i j => ?_)
      · rw [expandExp_zero, Finsupp.erase_same]
      · rw [expandExp_a, Finsupp.erase_ne (by simp [Fin.succ_ne_zero]), expOf_apply]; exact hc.2.2 j
      · rw [expandExp_b, Finsupp.erase_ne (by simp [Fin.succ_ne_zero]), expOf_apply]; exact hc.2.1 i
      · rw [show ((i.succ, j.succ) : Fin (k + 1) × Fin (k + 1)) = yIdx (i, j) from rfl, expandExp_y,
          Finsupp.erase_ne (by simp [yIdx, Fin.succ_ne_zero])]
        rfl
    · intro P _ hP; rw [ite_eq_right]; intro h; exact hP (hy P h)
    · intro h; exfalso; apply h
      exact Fintype.mem_piFinset.2 fun w => mem_range.2 (Nat.lt_succ_of_le (hc.1 w))
  · rw [ite_eq_right hc]
    refine sum_eq_zero fun P hP => ?_
    rw [ite_eq_right]
    intro h
    exfalso; apply hc
    have hPB := hy P h
    subst hPB
    refine ⟨fun w => Nat.lt_succ_iff.1 (mem_range.1 (Fintype.mem_piFinset.1 hP w)), fun i => ?_, fun j => ?_⟩
    · have := DFunLike.congr_fun h (i.succ, 0)
      rwa [expandExp_b, Finsupp.erase_ne (by simp [Fin.succ_ne_zero]), expOf_apply] at this
    · have := DFunLike.congr_fun h (0, j.succ)
      rwa [expandExp_a, Finsupp.erase_ne (by simp [Fin.succ_ne_zero]), expOf_apply] at this

/-- The `k × k` matrices of nonnegative integers with entries at most `r`, row sums `β` and column sums `α`. -/
def transports (k r : ℕ) (α β : Fin k → ℕ) : Finset (Fin k → Fin k → ℕ) :=
  (Fintype.piFinset fun _ => Fintype.piFinset fun _ => range (r + 1)).filter
    fun T => (∀ i, ∑ j, T i j = β i) ∧ ∀ j, ∑ i, T i j = α j

/-- If `β_i ≤ r` for all `i`, the bound on the entries is automatic. -/
lemma mem_transports {r : ℕ} {α β : Fin k → ℕ} (hβ : ∀ i, β i ≤ r) (T : Fin k → Fin k → ℕ) :
    T ∈ transports k r α β ↔ (∀ i, ∑ j, T i j = β i) ∧ ∀ j, ∑ i, T i j = α j := by
  rw [transports, mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => mem_range.2 ?_, h⟩⟩
  have := single_le_sum (fun j _ => Nat.zero_le (T i j)) (mem_univ j)
  have := h.1 i
  have := hβ i
  omega

/-- The entries of a monomial of `det(X)^r` are at most `r`. -/
lemma le_of_coeff_detX_pow_ne_zero {r : ℕ} {C : Fin k × Fin k →₀ ℕ} (h : (detX k ^ r).coeff C ≠ 0)
    (w : Fin k × Fin k) : C w ≤ r := by
  obtain ⟨i, j⟩ := w
  have hs := coeff_detX_pow_rowSum h i
  have := single_le_sum (fun j _ => Nat.zero_le (C (i, j))) (mem_univ j)
  omega

/-- **Lemma 2.2** at the cell `(0, 0)`. Let `M` be a `(k+1) × (k+1)` matrix of nonnegative integers whose row `0`
and column `0` sum to `r`, `B` the block obtained by deleting row `0` and column `0`, `α` row `0` and `β` column `0`
without the corner, and `e = r - M_00`. Then
`c_r(M) = (-1)^e ∑_T (∏_(i,j) binom(B_ij + T_ij, T_ij)) c_r(B + T)`, the sum over the matrices `T` with row sums `β`
and column sums `α` (`mem_transports`). -/
theorem detCoeff_transport {r : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ) (hrow : ∑ j, M 0 j = r)
    (hcol : ∑ i, M i 0 = r) :
    detCoeff r M = (-1) ^ (r - M 0 0) * ∑ T ∈ transports k r (fun j => M 0 j.succ) (fun i => M i.succ 0),
      (∏ i, ∏ j, ((M i.succ j.succ + T i j).choose (T i j) : ℤ)) *
        detCoeff r (Matrix.of fun i j => M i.succ j.succ + T i j) := by
  classical
  set g := detX k ^ r with hg
  have he : r - M 0 0 = ∑ j : Fin k, M 0 j.succ := by rw [Fin.sum_univ_succ] at hrow; omega
  set s : ℤ := (-1) ^ (∑ j : Fin k, M 0 j.succ) with hs
  have hss : s * s = 1 := by rw [hs, ← pow_add, ← two_mul, pow_mul]; simp
  -- `s c_r(M)` is a coefficient of `sigma(det(Y)^r)`
  have h1 := coeff_psi_detX_pow (expOf M) hrow
  have e1 : psi k (detX (k + 1) ^ r) = aeval (sigmaVal k) g := by
    rw [map_pow, psi_detX, hg, map_pow]
    congr 1
    exact (sigma_detX k).symm
  rw [e1, coeff_aeval_sigmaVal] at h1
  simp only [coeff_prod_sigmaVal_pow_erase] at h1
  -- reindex by `T = C - B`
  have h2 : ∑ C ∈ g.support, g.coeff C * (if TransportCond M ⇑C then ∏ w, ((C w).choose (lowerBlock M w) : ℤ) else 0)
      = ∑ T ∈ transports k r (fun j => M 0 j.succ) (fun i => M i.succ 0),
        (∏ i, ∏ j, ((M i.succ j.succ + T i j).choose (T i j) : ℤ)) *
          detCoeff r (Matrix.of fun i j => M i.succ j.succ + T i j) := by
    have hβ : ∀ i : Fin k, M i.succ 0 ≤ r := fun i => by
      rw [← hcol, Fin.sum_univ_succ]
      exact le_add_left (single_le_sum (fun i _ => Nat.zero_le (M (Fin.succ i) 0)) (mem_univ i))
    have hexp : ∀ (C : Fin k × Fin k →₀ ℕ), TransportCond M ⇑C →
        expOf (Matrix.of fun (i j : Fin k) => M i.succ j.succ + (C (i, j) - lowerBlock M (i, j))) = C :=
      fun C hC => by
        ext ⟨i, j⟩; have := hC.1 (i, j); simp only [expOf_apply, Matrix.of_apply, lowerBlock] at this ⊢; omega
    refine sum_bij_ne_zero (fun C _ _ => fun (i j : Fin k) => C (i, j) - lowerBlock M (i, j)) ?_ ?_ ?_ ?_
    · intro C hC hne
      have hcond : TransportCond M ⇑C := by by_contra h; simp [h] at hne
      exact (mem_transports hβ _).2 ⟨fun i => hcond.2.1 i, fun j => hcond.2.2 j⟩
    · intro C1 _ hne1 C2 _ hne2 heq
      have hc1 : TransportCond M ⇑C1 := by by_contra h; simp [h] at hne1
      have hc2 : TransportCond M ⇑C2 := by by_contra h; simp [h] at hne2
      ext ⟨i, j⟩
      have := congrFun (congrFun heq i) j
      have a1 := hc1.1 (i, j); have a2 := hc2.1 (i, j)
      omega
    · intro T hT hne
      replace hT := (mem_transports hβ _).1 hT
      set C := expOf (Matrix.of fun i j => M i.succ j.succ + T i j) with hC
      have hcond : TransportCond M ⇑C := by
        refine ⟨fun w => ?_, fun i => ?_, fun j => ?_⟩
        · simp [hC, lowerBlock]
        · simp only [hC, expOf_apply, Matrix.of_apply, lowerBlock, Nat.add_sub_cancel_left]; exact hT.1 i
        · simp only [hC, expOf_apply, Matrix.of_apply, lowerBlock, Nat.add_sub_cancel_left]; exact hT.2 j
      have hCT : (fun (i j : Fin k) => C (i, j) - lowerBlock M (i, j)) = T := by
        funext i j; simp [hC, lowerBlock]
      have hdet : g.coeff C ≠ 0 := by
        intro h0; apply hne; rw [detCoeff, ← hC, ← hg, h0, mul_zero]
      refine ⟨C, Finsupp.mem_support_iff.2 hdet, ?_, hCT⟩
      rw [ite_eq_left hcond]
      refine mul_ne_zero hdet (prod_ne_zero_iff.2 fun w _ => ?_)
      exact Nat.cast_ne_zero.2 (Nat.choose_pos (hcond.1 w)).ne'
    · intro C _ hne
      have hcond : TransportCond M ⇑C := by by_contra h; simp [h] at hne
      rw [ite_eq_left hcond, detCoeff, hexp C hcond, ← hg, mul_comm, Fintype.prod_prod_type]
      congr 1
      refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
      have := hcond.1 (i, j)
      simp only [lowerBlock] at this ⊢
      rw [Nat.add_sub_cancel' this, Nat.choose_symm this]
  rw [h2] at h1
  simp only [expOf_apply] at h1
  rw [he, h1, detCoeff, ← hs, mul_comm, mul_assoc, hss, mul_one]

/-- **Lemma 2.2.** Let `M` be a `(k+1) × (k+1)` matrix of nonnegative integers, `(u, v)` a cell such that row `u` and
column `v` sum to `r`, `B` the matrix obtained by deleting row `u` and column `v`, `α` row `u` without the entry in
column `v`, `β` column `v` without the entry in row `u`, and `e = r - M_uv`. Then
`c_r(M) = (-1)^(r(u+v) + e) ∑_T (∏_(i,j) binom(B_ij + T_ij, T_ij)) c_r(B + T)`, the sum over the matrices `T` with
row sums `β` and column sums `α`. (Rows and columns are numbered from `0`; the sign is the same as for the numbering
from `1` of the paper.) -/
theorem detCoeff_transport_cell {r : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ) (u v : Fin (k + 1))
    (hrow : ∑ j, M u j = r) (hcol : ∑ i, M i v = r) :
    detCoeff r M = (-1) ^ (r * (u + v : ℕ) + (r - M u v)) *
      ∑ T ∈ transports k r (fun j => M u (v.succAbove j)) (fun i => M (u.succAbove i) v),
        (∏ i, ∏ j, ((M (u.succAbove i) (v.succAbove j) + T i j).choose (T i j) : ℤ)) *
          detCoeff r (Matrix.of fun i j => M (u.succAbove i) (v.succAbove j) + T i j) := by
  set π := (Fin.cycleRange u).symm
  set π' := (Fin.cycleRange v).symm
  set M' := (M.submatrix π id).submatrix id π' with hM'
  have hM'apply : ∀ i j, M' i j = M (π i) (π' j) := fun i j => rfl
  have h0 : π 0 = u := Fin.cycleRange_symm_zero u
  have h0' : π' 0 = v := Fin.cycleRange_symm_zero v
  have hs : ∀ i, π i.succ = u.succAbove i := Fin.cycleRange_symm_succ u
  have hs' : ∀ j, π' j.succ = v.succAbove j := Fin.cycleRange_symm_succ v
  have hrow' : ∑ j, M' 0 j = r := by
    simp only [hM'apply, h0]; rw [← hrow]; exact Equiv.sum_comp π' (fun j => M u j)
  have hcol' : ∑ i, M' i 0 = r := by
    simp only [hM'apply, h0']; rw [← hcol]; exact Equiv.sum_comp π (fun i => M i v)
  have hdet : detCoeff r M' = (sgn π * sgn π') ^ r * detCoeff r M := by
    rw [hM', detCoeff_permCols, detCoeff_permRows]; ring
  have hsgn : sgn π * sgn π' = (-1) ^ (u + v : ℕ) := by
    simp only [π, π', sgn, Equiv.Perm.sign_symm, Fin.sign_cycleRange]; push_cast; ring
  have hsq : (sgn π * sgn π') * (sgn π * sgn π') = 1 := by
    rw [hsgn, ← pow_add, ← two_mul, pow_mul]; simp
  have hM : detCoeff r M = ((-1) ^ (u + v : ℕ)) ^ r * detCoeff r M' := by
    rw [hdet, ← hsgn, ← mul_assoc, ← mul_pow, hsq, one_pow, one_mul]
  rw [hM, detCoeff_transport M' hrow' hcol']
  simp only [hM'apply, h0, h0', hs, hs']
  rw [← pow_mul, pow_add, mul_comm (u + v : ℕ) r, mul_assoc]

end AlonTarsiConstants
