/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiConstants.PermanentUnitary

/-!
# Squarefree coefficients as averages over roots of unity

For a polynomial `p` over `ℂ` in finitely many variables, an exponent `N` with entries `0` or `1`, and `m` larger than
the total degree of `p` (`m ≥ 2`), with `ω` a primitive `m`-th root of unity:

  `m^|τ| [x^N] p = ∑_a (∏_v ω^(-(a_v) N_v)) p(z_a)`,  `z_a(v) = ω^(a_v)` if `N_v = 1` and `0` otherwise

(`coeff_eq_avg`). This is the device by which the paper's permanents are replaced: the coefficient becomes an
average of values of `p` at points whose nonzero coordinates have absolute value `1`.

Also: the inequality of arithmetic and geometric means in the form `∑_(j ∈ s) a_j ≤ |s| → ∏_(j ∈ s) a_j ≤ 1`
(`prod_le_one_of_sum_le_card`).
-/

namespace AlonTarsiConstants

open Finset MvPolynomial

/-- If `t` nonnegative reals indexed by `s` sum to at most `|s|`, their product is at most `1`. -/
lemma prod_le_one_of_sum_le_card {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ j ∈ s, 0 ≤ a j)
    (hsum : ∑ j ∈ s, a j ≤ s.card) : ∏ j ∈ s, a j ≤ 1 := by
  rcases Nat.eq_zero_or_pos s.card with h | hn
  · rw [card_eq_zero.1 h]; simp
  have hn' : (0 : ℝ) < s.card := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean_weighted (s := s) (fun _ => (s.card : ℝ)⁻¹) a
    (fun _ _ => by positivity) (by rw [sum_const, nsmul_eq_mul]; field_simp) ha
  rw [Real.finsetProd_rpow _ _ ha, ← mul_sum] at h
  have h2 : (s.card : ℝ)⁻¹ * ∑ j ∈ s, a j ≤ 1 := by
    rw [inv_mul_le_iff₀ hn', mul_one]; exact hsum
  replace h := h.trans h2
  have h0 : 0 ≤ ∏ j ∈ s, a j := prod_nonneg ha
  calc ∏ j ∈ s, a j = ((∏ j ∈ s, a j) ^ ((s.card : ℝ)⁻¹)) ^ s.card :=
        (Real.rpow_inv_natCast_pow h0 hn.ne').symm
    _ ≤ 1 ^ s.card := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) h _
    _ = 1 := one_pow _

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- The evaluation point `z_a`. -/
noncomputable def avgPoint (N : τ →₀ ℕ) (ω : ℂ) {m : ℕ} (a : τ → Fin m) : τ → ℂ :=
  fun v => if N v = 1 then ω ^ (a v : ℕ) else 0

/-- **Coefficient extraction by averaging.** -/
theorem coeff_eq_avg {m : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω m) (hm : 2 ≤ m) (p : MvPolynomial τ ℂ)
    (hdeg : p.totalDegree < m) (N : τ →₀ ℕ) (hN : ∀ v, N v ≤ 1) :
    (m : ℂ) ^ Fintype.card τ * p.coeff N = ∑ a : τ → Fin m,
      (∏ v, (ω ^ (a v : ℕ)) ^ ((m - 1) * N v)) * eval (avgPoint N ω a) p := by
  classical
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, mul_sum]
  rw [sum_comm]
  have hterm : ∀ β ∈ p.support, ∑ a : τ → Fin m,
      (∏ v, (ω ^ (a v : ℕ)) ^ ((m - 1) * N v)) * eval (avgPoint N ω a) (monomial β (p.coeff β)) =
        p.coeff β * if β = N then (m : ℂ) ^ Fintype.card τ else 0 := by
    intro β hβ
    have hβv : ∀ v, β v < m := fun v => by
      have h1 : β v ≤ β.degree := by
        rw [Finsupp.degree]
        by_cases hv : v ∈ β.support
        · exact single_le_sum (fun _ _ => Nat.zero_le _) hv
        · rw [Finsupp.notMem_support_iff.1 hv]; exact Nat.zero_le _
      have h2 : β.degree ≤ p.totalDegree := le_totalDegree hβ
      omega
    simp only [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have : ∀ a : τ → Fin m, (∏ v, (ω ^ (a v : ℕ)) ^ ((m - 1) * N v)) *
        (p.coeff β * ∏ v, avgPoint N ω a v ^ β v) =
          p.coeff β * ∏ v, ((ω ^ (a v : ℕ)) ^ ((m - 1) * N v) * avgPoint N ω a v ^ β v) := fun a => by
      rw [prod_mul_distrib]; ring
    simp only [this, ← mul_sum]
    congr 1
    simp only [avgPoint]
    rw [← Fintype.prod_sum (fun v (x : Fin m) => (ω ^ (x : ℕ)) ^ ((m - 1) * N v) *
      (if N v = 1 then ω ^ (x : ℕ) else 0) ^ β v)]
    have hv : ∀ v, ∑ x : Fin m, (ω ^ (x : ℕ)) ^ ((m - 1) * N v) * (if N v = 1 then ω ^ (x : ℕ) else 0) ^ β v =
        if β v = N v then (m : ℂ) else 0 := fun v => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hN v) with h | h
      · simp only [h, mul_zero, pow_zero, one_mul, zero_ne_one, ite_false]
        rcases Nat.eq_zero_or_pos (β v) with hb | hb
        · simp [hb]
        · simp [zero_pow hb.ne', hb.ne']
      · simp only [h, mul_one, ite_true, ← pow_add]
        have := sum_root_pow hω (m - 1 + β v)
        rw [Fin.sum_univ_eq_sum_range (fun x => (ω ^ x) ^ (m - 1 + β v))]
        simp_rw [← pow_mul, mul_comm _ (m - 1 + β v), pow_mul]
        rw [this]
        congr 1
        apply propext
        constructor
        · rintro ⟨q, hq⟩
          rcases q with _ | _ | q
          · omega
          · omega
          · have : 2 * m ≤ m * (q + 1 + 1) := by nlinarith
            have := hβv v
            omega
        · intro hb; rw [hb]; exact ⟨1, by omega⟩
    simp only [hv]
    split_ifs with hβN
    · subst hβN; simp
    · obtain ⟨v, hv'⟩ : ∃ v, β v ≠ N v := by
        by_contra h; push Not at h; exact hβN (Finsupp.ext h)
      exact prod_eq_zero (mem_univ v) (ite_eq_right hv')
  rw [sum_congr rfl hterm]
  by_cases hN' : N ∈ p.support
  · rw [sum_eq_single N]
    · simp; ring
    · intro β _ hβ; simp [hβ]
    · intro h; exact absurd hN' h
  · rw [sum_eq_zero fun β hβ => by
      have : β ≠ N := fun h => hN' (h ▸ hβ)
      simp [this], notMem_support_iff.1 hN']
    simp

end AlonTarsiConstants
