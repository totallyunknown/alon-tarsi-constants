/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# Weighted permanents

For a weight `w : Perm (Fin n) → ℤ` the weighted permanent is `wper w M = ∑_σ w σ ∏_i M (σ i) i`. The permanent
is the case `w = 1` (`wper_one`), the determinant the case `w = sign` (`wper_sign`). Every weighted permanent is
linear in each column (`wper_col_split`); this is the only property of `per` and `det` used by the XOR expansion
of the orbit sums.
-/

namespace WeightedPermanent

open Matrix Equiv Finset

variable {n : ℕ}

/-- The weighted permanent `∑_σ w σ ∏_i M (σ i) i`. -/
def wper (w : Perm (Fin n) → ℤ) (M : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  ∑ σ : Perm (Fin n), w σ * ∏ i, M (σ i) i

/-- The sign weight. -/
def sgnW (σ : Perm (Fin n)) : ℤ := ((Perm.sign σ : ℤˣ) : ℤ)

/-- The permanent is the weighted permanent with weight `1`. -/
theorem wper_one (M : Matrix (Fin n) (Fin n) ℤ) : wper 1 M = M.permanent := by
  simp [wper, Matrix.permanent]

/-- The determinant is the weighted permanent with the sign weight. -/
theorem wper_sign (M : Matrix (Fin n) (Fin n) ℤ) : wper sgnW M = M.det := by
  simp [wper, sgnW, Matrix.det_apply']

/-- Expansion of a weighted permanent along column `a`. -/
theorem wper_col_expand (w : Perm (Fin n) → ℤ) (M : Matrix (Fin n) (Fin n) ℤ) (a : Fin n) :
    wper w M = ∑ σ : Perm (Fin n), M (σ a) a * (w σ * ∏ i ∈ univ.erase a, M (σ i) i) := by
  unfold wper
  refine sum_congr rfl (fun σ _ => ?_)
  rw [← Finset.mul_prod_erase univ (fun i => M (σ i) i) (mem_univ a)]
  ring

/-- Linearity in one column: if column `a` equals `∑ c_l u_l + 2 x`, the weighted permanent splits
accordingly. -/
theorem wper_col_split (w : Perm (Fin n) → ℤ) (M : Matrix (Fin n) (Fin n) ℤ) (a : Fin n) {m : ℕ}
    (u : Fin m → Fin n → ℤ) (c : Fin m → ℤ) (x : Fin n → ℤ)
    (h : ∀ i, M i a = ∑ l, c l * u l i + 2 * x i) :
    wper w M = ∑ l, c l * wper w (M.updateCol a (u l)) + 2 * wper w (M.updateCol a x) := by
  have key : ∀ v : Fin n → ℤ, wper w (M.updateCol a v) =
      ∑ σ : Perm (Fin n), v (σ a) * (w σ * ∏ i ∈ univ.erase a, M (σ i) i) := by
    intro v
    rw [wper_col_expand]
    refine sum_congr rfl (fun σ _ => ?_)
    rw [updateCol_self]
    congr 2
    refine prod_congr rfl (fun i hi => ?_)
    rw [updateCol_ne (ne_of_mem_erase hi)]
  rw [wper_col_expand w M a]
  simp_rw [key, h, add_mul, sum_add_distrib, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

end WeightedPermanent
