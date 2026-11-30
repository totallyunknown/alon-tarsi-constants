/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiConstants.Transport
import AlonTarsiConstants.Constant

/-!
# Known divisors of `AT(15)` and `AT(16)` (Corollary 2.5)

Theorem 2.4 applied to `M = J_15 - I_15` with `r = 14` and to `M = J_16` with `r = 16` (in both cases `M! = 1`),
together with Lemma 2.1, gives

* `two_pow_mul_dvd_AT15`: `2^47 3^12 5^3 7` divides `AT(15)`;
* `two_pow_mul_dvd_AT16`: `2^53 3^10` divides `AT(16)`.

The exponents come from the closed form of Lemma 2.3 (`factorialMin_eq`), evaluated by `decide`:
`∑_{j=1}^{15} μ_p(14, j) = 58, 17, 5, 3` for `p = 2, 3, 5, 7`, and `∑_{j=1}^{16} μ_p(16, j) = 79, 22` for
`p = 2, 3`, while `v_p(14!) = 11, 5, 2, 2` and `v_p(16! 15!) = 26, 12`.

The factor `5 · 7 · 11 · 13` of `d_16 = 2^53 3^10 5 · 7 · 11 · 13` is due to Stones and Wanless
[D. S. Stones and I. M. Wanless, J. Combin. Theory Ser. A 119 (2012), Theorems 3.6 and 3.8]: `AT(n)` is divisible by
every `t ≤ n - 1` for even `n` such that `n - 1` is not prime. It enters as the hypothesis `StonesWanless16`
(`d16_dvd_AT16`).
-/

namespace AlonTarsiConstants

open Finset
open scoped Nat

/-- `M! = 1` for a matrix with entries `0` and `1`. -/
lemma prod_factorial_eq_one {k : ℕ} (M : Matrix (Fin k) (Fin k) ℕ) (hM : ∀ i j, M i j ≤ 1) :
    ∏ i, ∏ j, ((M i j)! : ℤ) = 1 :=
  prod_eq_one fun i _ => prod_eq_one fun j _ => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hM i j) with h | h <;> simp [h]

/-- Cancelling a known part of a factor: if `p^(a+b) ∣ c x` and `c = p^b m` with `p^a` coprime to `m`, then
`p^a ∣ x`. -/
lemma pow_dvd_of_pow_dvd_mul {p : ℤ} (hp : p ≠ 0) {a b : ℕ} {c x : ℤ} (h : p ^ (a + b) ∣ c * x) (hb : p ^ b ∣ c)
    (hm : IsCoprime (p ^ a) (c / p ^ b)) : p ^ a ∣ x := by
  obtain ⟨m, rfl⟩ := hb
  rw [Int.mul_ediv_cancel_left _ (pow_ne_zero _ hp)] at hm
  rw [pow_add, mul_comm (p ^ a), mul_assoc] at h
  exact hm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (pow_ne_zero _ hp)).1 h)

/-- The exponent `e` of Theorem 2.4 through the closed form of Lemma 2.3. -/
lemma transportExp_eq_formula (p r k : ℕ) [Fact p.Prime] :
    transportExp p r k = ∑ j ∈ range k, factorialMinFormula p r (j + 1) :=
  sum_congr rfl fun j _ => factorialMin_eq (by omega) r

/-- `p^e ∣ c_14(J_15 - I_15) = -14! AT(15)`. -/
lemma pow_dvd_AT15_aux (p : ℕ) :
    (p : ℤ) ^ transportExp p 14 15 ∣ (-1) ^ (15 : ℕ).choose 2 * (14 ! : ℤ) * alonTarsiConstant 15 := by
  have h := dvd_factorial_mul_detCoeff p 14 (JsubI 15)
  rw [prod_factorial_eq_one _ (fun i j => by simp only [JsubI, Matrix.of_apply]; split_ifs <;> omega), one_mul,
    show (14 : ℕ) = 15 - 1 from rfl, detCoeff_JsubI] at h
  exact h

/-- `p^e ∣ c_16(J_16) = 16! 15! AT(16)`. -/
lemma pow_dvd_AT16_aux (p : ℕ) :
    (p : ℤ) ^ transportExp p 16 16 ∣ (-1) ^ (16 : ℕ).choose 2 * (16 ! : ℤ) * (15 ! : ℤ) * alonTarsiConstant 16 := by
  have h := dvd_factorial_mul_detCoeff p 16 (allOnes 16)
  rw [prod_factorial_eq_one (allOnes 16) (fun i j => by simp [allOnes]), one_mul, detCoeff_J 16 (by decide)] at h
  exact h

/-- One prime of Corollary 2.5 for `n = 15`. -/
lemma prime_pow_dvd_AT15 (p a b : ℕ) [Fact p.Prime] (he : a + b ≤ ∑ j ∈ range 15, factorialMinFormula p 14 (j + 1))
    (hb : (p : ℤ) ^ b ∣ (-1) ^ (15 : ℕ).choose 2 * (14 ! : ℤ))
    (hm : IsCoprime ((p : ℤ) ^ a) ((-1) ^ (15 : ℕ).choose 2 * (14 ! : ℤ) / (p : ℤ) ^ b)) :
    (p : ℤ) ^ a ∣ alonTarsiConstant 15 := by
  have h := pow_dvd_AT15_aux p
  rw [transportExp_eq_formula] at h
  exact pow_dvd_of_pow_dvd_mul (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    ((pow_dvd_pow _ he).trans h) hb hm

/-- One prime of Corollary 2.5 for `n = 16`. -/
lemma prime_pow_dvd_AT16 (p a b : ℕ) [Fact p.Prime] (he : a + b ≤ ∑ j ∈ range 16, factorialMinFormula p 16 (j + 1))
    (hb : (p : ℤ) ^ b ∣ (-1) ^ (16 : ℕ).choose 2 * (16 ! : ℤ) * (15 ! : ℤ))
    (hm : IsCoprime ((p : ℤ) ^ a) ((-1) ^ (16 : ℕ).choose 2 * (16 ! : ℤ) * (15 ! : ℤ) / (p : ℤ) ^ b)) :
    (p : ℤ) ^ a ∣ alonTarsiConstant 16 := by
  have h := pow_dvd_AT16_aux p
  rw [transportExp_eq_formula] at h
  exact pow_dvd_of_pow_dvd_mul (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    ((pow_dvd_pow _ he).trans h) hb hm

local instance factPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance factPrimeSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- **Corollary 2.5, `n = 15`.** `2^47 3^12 5^3 7` divides `AT(15)`. -/
theorem two_pow_mul_dvd_AT15 : (2 ^ 47 * 3 ^ 12 * 5 ^ 3 * 7 : ℤ) ∣ alonTarsiConstant 15 := by
  have h2 : (2 : ℤ) ^ 47 ∣ alonTarsiConstant 15 := by
    have := prime_pow_dvd_AT15 2 47 11 (by decide) (by decide)
      (Int.isCoprime_iff_gcd_eq_one.2 (by decide))
    exact_mod_cast this
  have h3 : (3 : ℤ) ^ 12 ∣ alonTarsiConstant 15 := by
    have := prime_pow_dvd_AT15 3 12 5 (by decide) (by decide)
      (Int.isCoprime_iff_gcd_eq_one.2 (by decide))
    exact_mod_cast this
  have h5 : (5 : ℤ) ^ 3 ∣ alonTarsiConstant 15 := by
    have := prime_pow_dvd_AT15 5 3 2 (by decide) (by decide)
      (Int.isCoprime_iff_gcd_eq_one.2 (by decide))
    exact_mod_cast this
  have h7 : (7 : ℤ) ^ 1 ∣ alonTarsiConstant 15 := by
    have := prime_pow_dvd_AT15 7 1 2 (by decide) (by decide)
      (Int.isCoprime_iff_gcd_eq_one.2 (by decide))
    exact_mod_cast this
  rw [pow_one] at h7
  refine IsCoprime.mul_dvd ?_ (IsCoprime.mul_dvd ?_ (IsCoprime.mul_dvd ?_ h2 h3) h5) h7 <;>
    exact Int.isCoprime_iff_gcd_eq_one.2 (by decide)

/-- **Corollary 2.5, `n = 16`, the part from Theorem 2.4.** `2^53 3^10` divides `AT(16)`. -/
theorem two_pow_mul_dvd_AT16 : (2 ^ 53 * 3 ^ 10 : ℤ) ∣ alonTarsiConstant 16 := by
  have h2 : (2 : ℤ) ^ 53 ∣ alonTarsiConstant 16 := by
    have := prime_pow_dvd_AT16 2 53 26 (by decide) (by decide)
      (Int.isCoprime_iff_gcd_eq_one.2 (by decide))
    exact_mod_cast this
  have h3 : (3 : ℤ) ^ 10 ∣ alonTarsiConstant 16 := by
    have := prime_pow_dvd_AT16 3 10 12 (by decide) (by decide)
      (Int.isCoprime_iff_gcd_eq_one.2 (by decide))
    exact_mod_cast this
  exact IsCoprime.mul_dvd (Int.isCoprime_iff_gcd_eq_one.2 (by decide)) h2 h3

/-- The theorem of Stones and Wanless [JCTA 119 (2012), Theorems 3.6 and 3.8] for `n = 16`: every `t` with
`2 ≤ t ≤ 15` divides `AT(16)` (`n - 1 = 15` is not prime). Used as a hypothesis. -/
def StonesWanless16 : Prop := ∀ t : ℕ, 2 ≤ t → t ≤ 15 → (t : ℤ) ∣ alonTarsiConstant 16

/-- **Corollary 2.5, `n = 16`.** Given the theorem of Stones and Wanless, `d_16 = 2^53 3^10 5 · 7 · 11 · 13`
divides `AT(16)`. -/
theorem d16_dvd_AT16 (hSW : StonesWanless16) :
    (2 ^ 53 * 3 ^ 10 * 5 * 7 * 11 * 13 : ℤ) ∣ alonTarsiConstant 16 := by
  have h := two_pow_mul_dvd_AT16
  have h5 : (5 : ℤ) ∣ _ := hSW 5 (by norm_num) (by norm_num)
  have h7 : (7 : ℤ) ∣ _ := hSW 7 (by norm_num) (by norm_num)
  have h11 : (11 : ℤ) ∣ _ := hSW 11 (by norm_num) (by norm_num)
  have h13 : (13 : ℤ) ∣ _ := hSW 13 (by norm_num) (by norm_num)
  refine IsCoprime.mul_dvd ?_ (IsCoprime.mul_dvd ?_ (IsCoprime.mul_dvd ?_ (IsCoprime.mul_dvd ?_ h h5) h7) h11)
    h13 <;> exact Int.isCoprime_iff_gcd_eq_one.2 (by decide)

end AlonTarsiConstants
