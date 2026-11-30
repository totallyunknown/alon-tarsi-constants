/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# The bilinear Fischer pairing of polynomials

For polynomials `p, q` in finitely many variables over a commutative ring `R`,

  `⟨p, q⟩ = ∑_α α! p_α q_α`,  `α! = ∏_v (α_v)!`

(`fis p q`). Over the reals this is the Fischer inner product of Section 2 of the paper; here it is the bilinear
version (no complex conjugation), which is what the algebraic arguments need.

Main results:
* `fis_X_mul`: multiplication by a variable is adjoint to the partial derivative, `⟨x_v p, q⟩ = ⟨p, ∂_v q⟩`.
* `pderiv_lsubst`: the chain rule for a linear substitution `x_v ↦ ∑_u B_vu y_u` (`lsubst B`).
* `fis_lsubst`: the transpose property `⟨p ∘ B, q⟩ = ⟨p, q ∘ Bᵀ⟩` for a linear substitution `B` (rectangular
  allowed). Proof by induction on `p`, from the two previous items.
* `fis_monomial`, `eq_of_fis_monomial`: `⟨x^α, G⟩ = α! G_α`, so over a field of characteristic `0` a polynomial is
  determined by its pairings with monomials.
-/

namespace AlonTarsiConstants

open Finset MvPolynomial
open scoped Nat

variable {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
variable {R : Type*} [CommRing R]

/-- `α! = ∏_v (α_v)!`. -/
def mfact (α : σ →₀ ℕ) : ℕ := ∏ v, (α v)!

omit [DecidableEq σ] in
lemma mfact_pos (α : σ →₀ ℕ) : 0 < mfact α := prod_pos fun _ _ => Nat.factorial_pos _

lemma mfact_add_single (γ : σ →₀ ℕ) (v : σ) : mfact (γ + Finsupp.single v 1) = mfact γ * (γ v + 1) := by
  unfold mfact
  rw [← Finset.mul_prod_erase univ _ (mem_univ v), ← Finset.mul_prod_erase univ _ (mem_univ v)]
  have h : ∏ w ∈ univ.erase v, ((γ + Finsupp.single v 1 : σ →₀ ℕ) w)! = ∏ w ∈ univ.erase v, (γ w)! :=
    prod_congr rfl fun w hw => by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hw), add_zero]
  rw [h, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  ring

/-- The bilinear Fischer pairing `⟨p, q⟩ = ∑_α α! p_α q_α`. -/
def fis (p q : MvPolynomial σ R) : R := ∑ α ∈ p.support, (mfact α : R) * p.coeff α * q.coeff α

omit [DecidableEq σ] in
lemma fis_eq_sum {p : MvPolynomial σ R} {S : Finset (σ →₀ ℕ)} (hS : p.support ⊆ S) (q : MvPolynomial σ R) :
    fis p q = ∑ α ∈ S, (mfact α : R) * p.coeff α * q.coeff α := by
  refine sum_subset hS fun α _ hα => ?_
  rw [notMem_support_iff.1 hα]; ring

lemma fis_comm (p q : MvPolynomial σ R) : fis p q = fis q p := by
  classical
  rw [fis_eq_sum (subset_union_left (s₂ := q.support)), fis_eq_sum (subset_union_right (s₁ := p.support))]
  exact sum_congr rfl fun α _ => by ring

lemma fis_add_left (p₁ p₂ q : MvPolynomial σ R) : fis (p₁ + p₂) q = fis p₁ q + fis p₂ q := by
  classical
  have h1 : (p₁ + p₂).support ⊆ p₁.support ∪ p₂.support := support_add
  rw [fis_eq_sum h1, fis_eq_sum (subset_union_left (s₂ := p₂.support)),
    fis_eq_sum (subset_union_right (s₁ := p₁.support)), ← sum_add_distrib]
  exact sum_congr rfl fun α _ => by
    rw [show (p₁ + p₂).coeff α = p₁.coeff α + p₂.coeff α by simp]; ring

lemma fis_add_right (p q₁ q₂ : MvPolynomial σ R) : fis p (q₁ + q₂) = fis p q₁ + fis p q₂ := by
  rw [fis_comm, fis_add_left, fis_comm q₁, fis_comm q₂]

omit [DecidableEq σ] in
lemma fis_zero_left (q : MvPolynomial σ R) : fis 0 q = 0 := by simp [fis]

lemma fis_zero_right (p : MvPolynomial σ R) : fis p 0 = 0 := by rw [fis_comm, fis_zero_left]

omit [DecidableEq σ] in
lemma fis_C_mul_left (a : R) (p q : MvPolynomial σ R) : fis (C a * p) q = a * fis p q := by
  have hs : (C a * p).support ⊆ p.support := fun α hα => by
    rw [mem_support_iff, coeff_C_mul] at hα
    rw [mem_support_iff]; intro h; rw [h, mul_zero] at hα; exact hα rfl
  rw [fis_eq_sum hs, fis, mul_sum]
  exact sum_congr rfl fun α _ => by rw [coeff_C_mul]; ring

lemma fis_C_mul_right (a : R) (p q : MvPolynomial σ R) : fis p (C a * q) = a * fis p q := by
  rw [fis_comm, fis_C_mul_left, fis_comm]

lemma fis_sum_left {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) (q : MvPolynomial σ R) :
    fis (∑ i ∈ s, f i) q = ∑ i ∈ s, fis (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fis_zero_left]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, fis_add_left, ih]

lemma fis_sum_right {ι : Type*} (s : Finset ι) (p : MvPolynomial σ R) (f : ι → MvPolynomial σ R) :
    fis p (∑ i ∈ s, f i) = ∑ i ∈ s, fis p (f i) := by
  rw [fis_comm, fis_sum_left]; exact sum_congr rfl fun i _ => fis_comm _ _

/-- `⟨c x^α, G⟩ = α! c G_α`. -/
lemma fis_monomial (α : σ →₀ ℕ) (c : R) (G : MvPolynomial σ R) :
    fis (monomial α c) G = (mfact α : R) * c * G.coeff α := by
  rw [fis_eq_sum (support_monomial_subset) G, sum_singleton, coeff_monomial, ite_eq_left rfl]

/-- Over a field of characteristic `0`, a polynomial is determined by its pairings with monomials. -/
lemma eq_of_fis_monomial {K : Type*} [Field K] [CharZero K] {G G' : MvPolynomial σ K}
    (h : ∀ α, fis (monomial α 1) G = fis (monomial α 1) G') : G = G' := by
  ext α
  have := h α
  rw [fis_monomial, fis_monomial] at this
  simp only [mul_one] at this
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (mfact_pos α).ne') this

/-- **Adjointness**: `⟨x_v p, q⟩ = ⟨p, ∂_v q⟩`. -/
lemma fis_X_mul (v : σ) (p q : MvPolynomial σ R) : fis (X v * p) q = fis p (pderiv v q) := by
  classical
  set e : (σ →₀ ℕ) ↪ (σ →₀ ℕ) := addRightEmbedding (Finsupp.single v 1)
  have hsupp : (X v * p).support ⊆ p.support.map e := by
    intro α hα
    rw [mem_support_iff, coeff_X_mul'] at hα
    split_ifs at hα with hv
    · refine mem_map.2 ⟨α - Finsupp.single v 1, mem_support_iff.2 hα, ?_⟩
      simp only [e, addRightEmbedding_apply]
      refine tsub_add_cancel_of_le ?_
      rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)
    · exact absurd rfl hα
  rw [fis_eq_sum hsupp, sum_map, fis]
  refine sum_congr rfl fun γ _ => ?_
  simp only [e, addRightEmbedding_apply]
  rw [coeff_X_mul', ite_eq_left (by simp), add_tsub_cancel_right, coeff_pderiv, mfact_add_single]
  push_cast; ring

/-- The linear substitution `x_v ↦ ∑_u B_vu y_u`. -/
noncomputable def lsubst (B : σ → τ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial τ R :=
  aeval fun v => ∑ u, C (B v u) * X u

omit [Fintype σ] [DecidableEq σ] [DecidableEq τ] in
lemma lsubst_X (B : σ → τ → R) (v : σ) : lsubst B (X v) = ∑ u, C (B v u) * X u := by
  simp [lsubst]

omit [Fintype σ] [DecidableEq σ] [DecidableEq τ] in
lemma constantCoeff_lsubst (B : σ → τ → R) (q : MvPolynomial σ R) :
    constantCoeff (lsubst B q) = constantCoeff q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [lsubst]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp => simp [map_mul, hp, lsubst_X]

/-- **Chain rule** for a linear substitution: `∂_w (q ∘ D) = ∑_u D_uw (∂_u q) ∘ D`. -/
lemma pderiv_lsubst (D : σ → τ → R) (w : τ) (q : MvPolynomial σ R) :
    pderiv w (lsubst D q) = ∑ u, C (D u w) * lsubst D (pderiv u q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [lsubst]
  | add p q hp hq => simp [map_add, hp, hq, mul_add, sum_add_distrib]
  | mul_X p u0 hp =>
    set ℓ : MvPolynomial τ R := ∑ u, C (D u0 u) * X u with hℓ
    have hdℓ : pderiv w ℓ = C (D u0 w) := by
      rw [hℓ, map_sum]
      simp only [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, mul_zero, add_zero, Pi.single_apply,
        mul_ite, mul_one]
      rw [sum_ite_eq' univ w]; simp
    have h1 : pderiv w (lsubst D (p * X u0)) = pderiv w (lsubst D p) * ℓ + lsubst D p * C (D u0 w) := by
      rw [map_mul, lsubst_X, ← hℓ, Derivation.leibniz, hdℓ, smul_eq_mul, smul_eq_mul]; ring
    have h2 : ∀ u, lsubst D (pderiv u (p * X u0)) =
        lsubst D (pderiv u p) * ℓ + if u = u0 then lsubst D p else 0 := fun u => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X, map_add, map_mul, map_mul, lsubst_X, ← hℓ]
      by_cases hu : u = u0
      · subst hu; simp; ring
      · simp [Ne.symm hu, hu]; ring
    rw [h1, hp]
    simp only [h2, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, sum_mul]
    congr 1
    · exact sum_congr rfl fun u _ => by ring
    · ring

/-- **Transpose property** of the Fischer pairing: `⟨p ∘ B, q⟩ = ⟨p, q ∘ Bᵀ⟩`. -/
theorem fis_lsubst (B : σ → τ → R) (p : MvPolynomial σ R) (q : MvPolynomial τ R) :
    fis (lsubst B p) q = fis p (lsubst (fun u v => B v u) q) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C a =>
    have hC : lsubst B (C a) = C a := by simp [lsubst]
    have h := constantCoeff_lsubst (fun u v => B v u) q
    rw [constantCoeff_eq, constantCoeff_eq] at h
    rw [hC, C_apply, C_apply, fis_monomial, fis_monomial, h]
    simp [mfact]
  | add p₁ p₂ h₁ h₂ => rw [map_add, fis_add_left, fis_add_left, h₁, h₂]
  | mul_X p v hp =>
    rw [map_mul, lsubst_X, mul_sum, fis_sum_left, mul_comm p, fis_X_mul, pderiv_lsubst]
    simp only [mul_comm (lsubst B p), mul_assoc, fis_C_mul_left, fis_X_mul]
    rw [fis_sum_right]
    refine sum_congr rfl fun u _ => ?_
    rw [fis_C_mul_right, hp]

end AlonTarsiConstants
