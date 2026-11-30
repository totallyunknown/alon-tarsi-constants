/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# The factorial minimum (Lemma 2.3)

For a prime `p`, `r ≥ 0` and `k ≥ 1`, `μ_p(r, k)` (`factorialMin p r k`) is the least value of
`v_p(x_1! ⋯ x_k!)` over all `x : Fin k → ℕ` with `x_1 + ⋯ + x_k = r`. Lemma 2.3 of the paper gives the closed form

  `μ_p(r, k) = ∑_{h ≥ 1} max(⌊(r + k - 1) / p^h⌋ - k + 1, 0)`

(`factorialMin_eq`). In Lean the closed form is `factorialMinFormula p r k`: the sum runs over `1 ≤ h ≤ r`, which
contains all nonzero terms, and the truncated subtraction of `ℕ` plays the role of `max(·, 0)`.

## Proof

* Lower bound (`factorialMinFormula_le`): by Legendre's formula `v_p(x!) = ∑_{h ≥ 1} ⌊x / p^h⌋`, and for each `h`
  the inequality `x_j < q (⌊x_j / q⌋ + 1)` with `q = p^h`, summed over `j`, gives
  `∑_j ⌊x_j / q⌋ ≥ ⌊(r + k - 1) / q⌋ - (k - 1)`.
* The bound is attained (`exists_attain`), by strong induction on `r`: with
  `Q_0 = max(⌊(r + k - 1) / p⌋ - k + 1, 0)` one has `p Q_0 ≤ r ≤ p Q_0 + k (p - 1)`; take a minimiser `q` for
  `(Q_0, k)` and digits `s_j < p` with `∑ s_j = r - p Q_0`, and put `x_j = p q_j + s_j`. Then
  `v_p(∏ x_j!) = Q_0 + v_p(∏ q_j!)`, and the closed form satisfies the same recursion (`formula_succ`).
-/

namespace AlonTarsiConstants

open Finset
open scoped Nat

/-- `μ_p(r, k)`: the least value of `v_p(x_1! ⋯ x_k!)` over all `x : Fin k → ℕ` with sum `r`. -/
noncomputable def factorialMin (p r k : ℕ) : ℕ :=
  sInf ((fun x : Fin k → ℕ => padicValNat p (∏ j, (x j)!)) '' {x | ∑ j, x j = r})

/-- One term of the closed form: `max(⌊(r + k - 1) / p^h⌋ - k + 1, 0)` as a truncated difference. -/
def fmTerm (p r k h : ℕ) : ℕ := (r + k - 1) / p ^ h - (k - 1)

/-- The closed form of Lemma 2.3: `∑_{1 ≤ h ≤ r} max(⌊(r + k - 1) / p^h⌋ - k + 1, 0)`. -/
def factorialMinFormula (p r k : ℕ) : ℕ := ∑ h ∈ Ico 1 (r + 1), fmTerm p r k h

variable {p : ℕ}

/-- `v_p` of a product of factorials is the sum of the `v_p` of the factorials. -/
lemma padicValNat_prod_factorial [Fact p.Prime] {k : ℕ} (x : Fin k → ℕ) :
    padicValNat p (∏ j, (x j)!) = ∑ j, padicValNat p (x j)! := by
  classical
  induction (univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, padicValNat.mul (Nat.factorial_ne_zero _)
      (prod_ne_zero_iff.2 fun j _ => Nat.factorial_ne_zero _), ih]

/-- The terms of the closed form vanish once `p^h > r`. -/
lemma fmTerm_eq_zero (hp : 1 < p) {r k h : ℕ} (hk : 1 ≤ k) (hh : r < p ^ h) : fmTerm p r k h = 0 := by
  unfold fmTerm
  have hq : 0 < p ^ h := by positivity
  have h1 : r + 1 ≤ p ^ h := hh
  have h2 : r + k ≤ k * p ^ h := by nlinarith
  have : (r + k - 1) / p ^ h < k := by
    rw [Nat.div_lt_iff_lt_mul hq]
    have : k * p ^ h = p ^ h * k := mul_comm _ _
    omega
  omega

/-- The closed form may be summed over any range `1 ≤ h < b` with `b > r`. -/
lemma factorialMinFormula_eq_sum (hp : 1 < p) {r k b : ℕ} (hk : 1 ≤ k) (hb : r < b) :
    factorialMinFormula p r k = ∑ h ∈ Ico 1 b, fmTerm p r k h := by
  unfold factorialMinFormula
  refine sum_subset (Ico_subset_Ico_right (by omega)) fun h hh hn => ?_
  simp only [mem_Ico, not_and, not_lt] at hh hn
  exact fmTerm_eq_zero hp hk (lt_of_lt_of_le (Nat.lt_pow_self hp)
    (Nat.pow_le_pow_right (by omega) (by have := hn hh.1; omega)))

/-- Legendre's formula, summed over `1 ≤ h < b` for any `b > x`. -/
lemma padicValNat_factorial_sum [hp : Fact p.Prime] {x b : ℕ} (hb : x < b) :
    padicValNat p x ! = ∑ h ∈ Ico 1 b, x / p ^ h := by
  refine padicValNat_factorial ?_
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp; omega
  · exact lt_of_le_of_lt (Nat.log_le_self p x) hb

/-- The termwise inequality: `⌊(r + k - 1) / q⌋ - (k - 1) ≤ ∑_j ⌊x_j / q⌋` when `∑_j x_j = r`. -/
lemma fmTerm_le_sum {q k r : ℕ} (hq : 0 < q) (hk : 1 ≤ k) (x : Fin k → ℕ) (hx : ∑ j, x j = r) :
    (r + k - 1) / q - (k - 1) ≤ ∑ j, x j / q := by
  have h1 : ∀ j, x j + 1 ≤ q * (x j / q + 1) := fun j => Nat.lt_mul_div_succ (x j) hq
  have h2 : r + k ≤ q * (∑ j, x j / q + k) := by
    calc r + k = ∑ j, (x j + 1) := by simp [sum_add_distrib, hx]
      _ ≤ ∑ j, q * (x j / q + 1) := sum_le_sum fun j _ => h1 j
      _ = q * (∑ j, x j / q + k) := by simp [mul_sum, sum_add_distrib, mul_add, mul_comm]
  have h3 : (r + k - 1) / q < ∑ j, x j / q + k := by
    rw [Nat.div_lt_iff_lt_mul hq]
    have : q * (∑ j, x j / q + k) = (∑ j, x j / q + k) * q := mul_comm _ _
    omega
  omega

/-- **Lemma 2.3, lower bound.** For `x : Fin k → ℕ` with sum `r`,
`∑_{h ≥ 1} max(⌊(r + k - 1) / p^h⌋ - k + 1, 0) ≤ v_p(x_1! ⋯ x_k!)`. -/
theorem factorialMinFormula_le [hp : Fact p.Prime] {r k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℕ)
    (hx : ∑ j, x j = r) : factorialMinFormula p r k ≤ padicValNat p (∏ j, (x j)!) := by
  have hxr : ∀ j, x j ≤ r := fun j => hx ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
  rw [padicValNat_prod_factorial, factorialMinFormula]
  calc ∑ h ∈ Ico 1 (r + 1), fmTerm p r k h ≤ ∑ h ∈ Ico 1 (r + 1), ∑ j, x j / p ^ h :=
        sum_le_sum fun h _ => fmTerm_le_sum (pow_pos hp.out.pos h) hk x hx
    _ = ∑ j, ∑ h ∈ Ico 1 (r + 1), x j / p ^ h := sum_comm
    _ = ∑ j, padicValNat p (x j)! :=
        sum_congr rfl fun j _ => (padicValNat_factorial_sum (by have := hxr j; omega)).symm

/-- Every `t ≤ k c` is a sum of `k` numbers `≤ c`. -/
lemma exists_digits (c : ℕ) : ∀ (k t : ℕ), t ≤ k * c → ∃ s : Fin k → ℕ, (∀ j, s j ≤ c) ∧ ∑ j, s j = t
  | 0, t, ht => ⟨fun _ => 0, fun j => j.elim0, by simp at ht ⊢; omega⟩
  | k + 1, t, ht => by
    obtain ⟨s, hs, hsum⟩ := exists_digits c k (t - min t c) (by rw [Nat.add_mul] at ht; omega)
    refine ⟨Fin.cons (min t c) s, fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simpa using hs j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hsum]
      omega

/-- The recursion of the closed form: `F(r) = Q_0 + F(Q_0)` with `Q_0 = max(⌊(r + k - 1) / p⌋ - k + 1, 0)`. -/
lemma formula_succ (hp : 1 < p) {r k : ℕ} (hk : 1 ≤ k) :
    factorialMinFormula p r k = fmTerm p r k 1 + factorialMinFormula p (fmTerm p r k 1) k := by
  set Q := fmTerm p r k 1 with hQ
  have hQr : Q ≤ r := by
    simp only [hQ, fmTerm, pow_one]
    have := Nat.div_le_self (r + k - 1) p
    have : (r + k - 1) / p ≤ r + k - 1 := Nat.div_le_self _ _
    omega
  -- shift: fmTerm p r k (h + 1) = fmTerm p Q k h
  have hshift : ∀ h, fmTerm p r k (h + 1) = fmTerm p Q k h := by
    intro h
    simp only [fmTerm] at hQ ⊢
    rw [pow_succ, mul_comm, ← Nat.div_div_eq_div_mul]
    by_cases hc : k - 1 ≤ (r + k - 1) / p
    · have : Q + k - 1 = (r + k - 1) / p := by rw [hQ, pow_one]; omega
      rw [this]
    · have h0 : Q = 0 := by rw [hQ, pow_one]; omega
      rw [h0]
      have a1 : (r + k - 1) / p / p ^ h ≤ k - 1 := le_trans (Nat.div_le_self _ _) (by omega)
      have a2 : (0 + k - 1) / p ^ h ≤ k - 1 := le_trans (Nat.div_le_self _ _) (by omega)
      omega
  rw [factorialMinFormula_eq_sum hp hk (show r < r + 2 by omega),
    factorialMinFormula_eq_sum hp hk (show Q < r + 1 by omega), sum_Ico_eq_sum_range, sum_Ico_eq_sum_range,
    show r + 2 - 1 = r + 1 by omega, show r + 1 - 1 = r by omega, sum_range_succ']
  have h0 : fmTerm p r k (1 + 0) = Q := by rw [hQ]
  rw [h0, add_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show 1 + (i + 1) = (1 + i) + 1 by omega, hshift]

/-- Two facts on `Q_0 = max(⌊(r + k - 1) / p⌋ - k + 1, 0)`: `p Q_0 ≤ r` and `r + k ≤ p Q_0 + p k`. -/
lemma fmTerm_one_bounds (hp : 1 < p) {r k : ℕ} (hk : 1 ≤ k) :
    p * fmTerm p r k 1 ≤ r ∧ r + k ≤ p * fmTerm p r k 1 + p * k := by
  set D := (r + k - 1) / p with hD
  have hQ : fmTerm p r k 1 = D - (k - 1) := by simp [fmTerm, hD]
  have h1 : p * D ≤ r + k - 1 := Nat.mul_div_le _ _
  have h2 : r + k - 1 < p * (D + 1) := Nat.lt_mul_div_succ _ (by omega)
  have h3 : k - 1 ≤ p * (k - 1) := Nat.le_mul_of_pos_left _ (by omega)
  have h4 : p * k = p * (k - 1) + p := by
    rw [← Nat.mul_succ]; congr 1; omega
  rw [Nat.mul_succ] at h2
  rw [hQ]
  by_cases hc : k - 1 ≤ D
  · have h5 : p * (D - (k - 1)) + p * (k - 1) = p * D := by rw [← Nat.mul_add]; congr 1; omega
    constructor <;> omega
  · have h5 : D - (k - 1) = 0 := by omega
    have h6 : p * D ≤ p * (k - 1) := Nat.mul_le_mul_left _ (by omega)
    rw [h5, Nat.mul_zero]
    constructor <;> omega

/-- **Lemma 2.3, attainment.** For `k ≥ 1` there is `x : Fin k → ℕ` with sum `r` and
`v_p(x_1! ⋯ x_k!) = ∑_{h ≥ 1} max(⌊(r + k - 1) / p^h⌋ - k + 1, 0)`. -/
theorem exists_attain [hp : Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    ∃ x : Fin k → ℕ, ∑ j, x j = r ∧ padicValNat p (∏ j, (x j)!) = factorialMinFormula p r k := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  have hp1 : 1 < p := hp.out.one_lt
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨fun _ => 0, by simp, by simp [factorialMinFormula]⟩
  set Q := fmTerm p r k 1 with hQ
  obtain ⟨b1, b2⟩ := fmTerm_one_bounds hp1 hk (r := r)
  rw [← hQ] at b1 b2
  have hQr : Q < r := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · omega
    · have : 2 * Q ≤ p * Q := Nat.mul_le_mul_right _ hp1
      omega
  obtain ⟨q, hqsum, hqv⟩ := ih Q hQr
  have hkp : k * (p - 1) = p * k - k := by rw [Nat.mul_sub_one, mul_comm]
  obtain ⟨s, hs, hssum⟩ := exists_digits (p - 1) k (r - p * Q) (by omega)
  refine ⟨fun j => p * q j + s j, ?_, ?_⟩
  · rw [sum_add_distrib, ← mul_sum, hqsum, hssum]; omega
  · rw [padicValNat_prod_factorial, formula_succ hp1 hk, ← hQ, ← hqv, padicValNat_prod_factorial,
      ← hqsum]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have hsj : s j < p := by have := hs j; omega
    rw [padicValNat_factorial_mul_add _ hsj, padicValNat_factorial_mul, add_comm]

/-- **Lemma 2.3.** For a prime `p` and `k ≥ 1`,
`μ_p(r, k) = ∑_{h ≥ 1} max(⌊(r + k - 1) / p^h⌋ - k + 1, 0)`. -/
theorem factorialMin_eq [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    factorialMin p r k = factorialMinFormula p r k := by
  obtain ⟨x, hx, hv⟩ := exists_attain (p := p) hk r
  have h1 : factorialMin p r k ≤ padicValNat p (∏ j, (x j)!) := Nat.sInf_le ⟨x, hx, rfl⟩
  refine le_antisymm (hv ▸ h1) (le_csInf ⟨padicValNat p (∏ j, (x j)!), x, hx, rfl⟩ ?_)
  rintro _ ⟨y, hy, rfl⟩
  exact factorialMinFormula_le hk y hy

/-- `p ^ μ_p(r, k)` divides `x_1! ⋯ x_k!` whenever `x_1 + ⋯ + x_k = r`. -/
theorem pow_factorialMin_dvd {k r : ℕ} (x : Fin k → ℕ) (hx : ∑ j, x j = r) :
    p ^ factorialMin p r k ∣ ∏ j, (x j)! := by
  have h1 : factorialMin p r k ≤ padicValNat p (∏ j, (x j)!) := Nat.sInf_le ⟨x, hx, rfl⟩
  exact (pow_dvd_pow p h1).trans pow_padicValNat_dvd

end AlonTarsiConstants
