/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiConstants.Bounds
import AlonTarsiConstants.LaplaceCS
import AlonTarsiConstants.Cayley

/-!
# Lemma 2.7 (the half-size bound) and the values of `AT(15)` and `AT(16)` as in the paper

**Lemma 2.7** (`halfSizeLemma`): for a `k × k` matrix `M` with entries in `{0, 1}` and all row sums `r`, and
`k = k_1 + k_2` with `k_1, k_2 ≥ 1`,

  `c_r(M)^2 ≤ β(k_1, r) β(k_2, r)`,  `β(s, r) = ∏_{i=1}^s (r+i-1)!/(i-1)!`.

Proof.
* Laplace expansion along the upper `k_1` rows and Cauchy-Schwarz: `c_r(M)^2 ≤ Q(N_1) Q(N_2)`, with `N_1, N_2` the
  upper and lower rows of `M` (`sq_detCoeff_le`, `AlonTarsiConstants.LaplaceCS`).
* `|Q(N)| ≤ ⟨det^r, det^r⟩` for the generic `n × n` matrix (`norm_Qsum_le`, `AlonTarsiConstants.QBound`), by an
  average over `SU(n)` against the Haar measure.
* `⟨det^r, det^r⟩ = ∏_{s=1}^r ∏_{i<n} (s+i) = β(n, r)` (`fis_detC_pow`, Cayley's identity, and `prod_eq_beta`).

With Lemma 2.7 proved, the values of `AT(15)` and `AT(16)` follow as in the paper from the residues of the
computation and the literature input (Berndsen's congruence for `n = 15`, the theorem of Stones and Wanless for
`n = 16`): `alonTarsiConstant_15_paper`, `alonTarsiConstant_16_paper`.
-/

namespace AlonTarsiConstants

open Finset
open scoped Nat

/-- `∏_{s<r} (i+1+s) · i! = (i+r)!`. -/
lemma prod_range_mul_factorial (i : ℕ) : ∀ r : ℕ, (∏ s ∈ range r, (i + 1 + s)) * i ! = (i + r)!
  | 0 => by simp
  | r + 1 => by
    rw [prod_range_succ, mul_right_comm, prod_range_mul_factorial i r, show i + (r + 1) = (i + r) + 1 by ring,
      Nat.factorial_succ]
    ring

/-- `∏_{s<r} ∏_{i<n} (s+1+i) = β(n, r)`. -/
lemma prod_eq_beta (n r : ℕ) : ∏ s ∈ range r, ∏ i ∈ range n, (s + 1 + i) = beta n r := by
  rw [prod_comm, beta]
  refine prod_congr rfl fun i _ => ?_
  rw [eq_comm, Nat.div_eq_iff_eq_mul_left (Nat.factorial_pos i) ⟨_, by rw [mul_comm,
    prod_range_mul_factorial i r, add_comm]⟩, add_comm r i, ← prod_range_mul_factorial i r]
  congr 1
  refine prod_congr rfl fun s _ => ?_
  ring

lemma Qsum_nonneg (n k r : ℕ) (N : Fin n × Fin k →₀ ℕ) : 0 ≤ Qsum n k r N :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- `Q(N) ≤ β(n, r)`. -/
theorem Qsum_le_beta {n k r : ℕ} (hn : 0 < n) (N : Fin n × Fin k →₀ ℕ) (hN : ∀ v, N v ≤ 1)
    (hdeg : N.degree = n * r) : Qsum n k r N ≤ beta n r := by
  have h := norm_Qsum_le hn N hN hdeg
  rw [← prod_eq_beta]
  rw [fis_detC_pow hn] at h
  have e : (∏ s ∈ range r, ∏ i ∈ range n, ((s + 1 + i : ℕ) : ℂ)) =
      ((∏ s ∈ range r, ∏ i ∈ range n, (s + 1 + i) : ℕ) : ℂ) := by push_cast; rfl
  rw [e, Complex.norm_natCast, Complex.norm_intCast] at h
  have h2 : (Qsum n k r N : ℝ) ≤ ((∏ s ∈ range r, ∏ i ∈ range n, (s + 1 + i) : ℕ) : ℝ) := (le_abs_self _).trans h
  exact_mod_cast h2

/-- **Lemma 2.7.** -/
theorem halfSizeLemma : HalfSizeLemma := by
  intro k₁ k₂ r M h₁ h₂ hM hrow
  have hdeg₁ : (topExp M).degree = k₁ * r := by
    rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type]
    simp only [topExp_apply, hrow, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hdeg₂ : (botExp M).degree = k₂ * r := by
    rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type]
    simp only [botExp_apply, hrow, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hQ₁ := Qsum_le_beta (k := k₁ + k₂) (by omega) (topExp M) (fun v => hM _ _) hdeg₁
  have hQ₂ := Qsum_le_beta (k := k₁ + k₂) (by omega) (botExp M) (fun v => hM _ _) hdeg₂
  exact (sq_detCoeff_le r M).trans
    (mul_le_mul hQ₁ hQ₂ (Qsum_nonneg _ _ _ _) (by positivity))

/-- **Theorem 1.1, `n = 15`, as in the paper**: given the fourteen residues of the computation and Berndsen's
congruence, `AT(15) = -3995849544144290115745505286477796810240248915853049856000000`. -/
theorem alonTarsiConstant_15_paper (hres : HasResidues primary15b (alonTarsiConstant 15)) (hBe : Berndsen15) :
    alonTarsiConstant 15 = value15 :=
  alonTarsiConstant_15_of_lemma hres hBe halfSizeLemma

/-- **Theorem 1.1, `n = 16`, as in the paper**: given the residues of the computation and the theorem of Stones and
Wanless, `AT(16) = 10226392768122068896613190789663904510054769039698648521737239787470848000000`. -/
theorem alonTarsiConstant_16_paper (hres : HasResidues primary16 (alonTarsiConstant 16))
    (hSW : StonesWanless16) :
    alonTarsiConstant 16 =
      10226392768122068896613190789663904510054769039698648521737239787470848000000 :=
  alonTarsiConstant_16_of_lemma hres hSW halfSizeLemma

end AlonTarsiConstants
