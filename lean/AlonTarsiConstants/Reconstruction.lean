/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiConstants.Divisors

/-!
# Reconstruction of `AT(11)` to `AT(16)` from residues (Section 4, Table 2)

The program of the paper computes `AT(n)` modulo several primes and combines the residues by the Chinese remainder
theorem. This file checks the integer arithmetic of that step: for each `n = 11, …, 16` and every integer `x`,

  if `x` has the residues of the primary primes (`HasResidues`), is divisible by the known divisor `d`
  (`n = 15, 16`), and satisfies `|x| ≤ B`, then `x` is the value of Table 1 (`reconstruction_n`).

The proof: the value itself has these residues and is divisible by `d` (checked by `decide`), the primes are pairwise
coprime and coprime to `d`, so `d ∏ p` divides `x - value` (`prod_dvd_sub_of_residues`); and
`|x - value| ≤ 2B < d ∏ p`. In addition the value has the residue of the control prime (`value_n_control`), which
was not used for the reconstruction. For `n = 14` all nine primes are used and there is no control prime.

For `n = 15` there are two reconstructions. The paper (`reconstruction15_paper`, `alonTarsiConstant_15_of_lemma`)
uses fourteen primes (all except the control prime `65357`), the divisor `2^47 3^12 5^3 7` of Corollary 2.5, the
congruence `AT(15) ≡ 65 (mod 13^2)` from Berndsen's theorem (hypothesis `Berndsen15`) and the bound
`(14! AT(15))^2 ≤ β(7, 14) β(8, 14)` of Lemma 2.7 (hypothesis `HalfSizeLemma` here; it is proved as
`halfSizeLemma` in `AlonTarsiConstants.HalfSize`, which also states `alonTarsiConstant_15_paper` without it);
uniqueness holds because
`4 β(7, 14) β(8, 14) < (13^2 d_15 14! ∏ p)^2` (`eq_of_dvd_sub_sq`). The second reconstruction
(`reconstruction15`, and `alonTarsiConstant_15_eq` in `AlonTarsiConstants.Bounds`) uses all fifteen primes, the
divisor and the Brègman bound `2^312`; it needs no literature input besides the residues.

The residues are the output of the computation and enter as hypotheses. The bounds `B` are integers at least the
bounds of the paper: `2^126, 2^163, 2^207, 2^256, 2^312` for `n = 11, …, 15` (Lemma 2.6 gives
`2^125.3, …, 2^311.2`, see `AlonTarsiConstants.Bounds`), and for `n = 16` the exact value
`β(8, 16) / (16! 15!)` of Lemma 2.7 (`halfBound16`), with `β(s, r) = ∏_{i=1}^s (r+i-1)!/(i-1)!` (`beta`).

The theorems `alonTarsiConstant_n` instantiate `x = AT(n)`: the divisors for `n = 15, 16` come from Corollary 2.5
(`two_pow_mul_dvd_AT15`, `d16_dvd_AT16`); for `n = 16` the bound comes from Lemma 2.7 (its special case
`HalfSizeBound 8`, which follows from the general `HalfSizeLemma` by `halfSizeBound8_of_lemma`) and Lemma 2.1 (2).
-/

namespace AlonTarsiConstants

open Finset
open scoped Nat

/-- `x` has the residue `q.2` modulo `q.1` for every pair `q` of the list. -/
def HasResidues (l : List (ℕ × ℤ)) (x : ℤ) : Prop := ∀ q ∈ l, x ≡ q.2 [ZMOD (q.1 : ℤ)]

instance (l : List (ℕ × ℤ)) (x : ℤ) : Decidable (HasResidues l x) := by
  unfold HasResidues; infer_instance

/-- The product of the moduli of the list. -/
def modulus (l : List (ℕ × ℤ)) : ℕ := (l.map Prod.fst).prod

/-- **Chinese remainder theorem.** If the moduli are pairwise coprime and `x`, `y` have the same residues, then the
product of the moduli divides `x - y`. -/
theorem prod_dvd_sub_of_residues : ∀ (l : List (ℕ × ℤ)), (l.map Prod.fst).Pairwise Nat.Coprime →
    ∀ {x y : ℤ}, HasResidues l x → HasResidues l y → (modulus l : ℤ) ∣ x - y
  | [], _, _, _, _, _ => by simp [modulus]
  | q :: t, hc, x, y, hx, hy => by
    rw [List.map_cons, List.pairwise_cons] at hc
    have h1 : (q.1 : ℤ) ∣ x - y :=
      Int.ModEq.dvd ((hy q (List.mem_cons_self ..)).trans (hx q (List.mem_cons_self ..)).symm)
    have h2 : (modulus t : ℤ) ∣ x - y := prod_dvd_sub_of_residues t hc.2
      (fun q' hq' => hx q' (List.mem_cons_of_mem _ hq')) (fun q' hq' => hy q' (List.mem_cons_of_mem _ hq'))
    have hcop : Nat.Coprime q.1 (modulus t) := Nat.coprime_list_prod_right_iff.2 hc.1
    have : (modulus (q :: t) : ℤ) = q.1 * modulus t := by simp [modulus]
    rw [this]
    exact (Nat.isCoprime_iff_coprime.2 hcop).mul_dvd h1 h2

/-- A multiple of `m` with absolute value at most `2B < m` is zero. -/
theorem eq_of_dvd_sub {m x y B : ℤ} (h : m ∣ x - y) (hx : |x| ≤ B) (hy : |y| ≤ B) (hB : 2 * B < m) : x = y := by
  have : |x - y| < m := lt_of_le_of_lt ((abs_sub _ _).trans (by linarith)) hB
  exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h this)

/-- Reconstruction with a known divisor `d` coprime to the moduli. -/
theorem eq_of_residues {l : List (ℕ × ℤ)} (hc : (l.map Prod.fst).Pairwise Nat.Coprime) {d : ℕ}
    (hd : Nat.Coprime d (modulus l)) {x y B : ℤ} (hx : HasResidues l x) (hy : HasResidues l y)
    (hdx : (d : ℤ) ∣ x) (hdy : (d : ℤ) ∣ y) (hxB : |x| ≤ B) (hyB : |y| ≤ B) (hB : 2 * B < d * modulus l) :
    x = y :=
  eq_of_dvd_sub ((Nat.isCoprime_iff_coprime.2 hd).mul_dvd (dvd_sub hdx hdy)
    (prod_dvd_sub_of_residues l hc hx hy)) hxB hyB hB

/-! ## Data: values, primary residues and control residues -/

/-- `AT(11)` (Table 1). -/
def value11 : ℤ := 9904985329671708711321600
/-- `AT(12)` (Table 1). -/
def value12 : ℤ := 10643344143791234193695528976384000
/-- `AT(13)` (Table 1). -/
def value13 : ℤ := -73133376277649894424387922335746752512000
/-- `AT(14)` (Table 1). -/
def value14 : ℤ := 24040533935192477180932610082418587721375363891200000
/-- `AT(15)` (Table 1). -/
def value15 : ℤ := -3995849544144290115745505286477796810240248915853049856000000
/-- `AT(16)` (Table 1). -/
def value16 : ℤ := 10226392768122068896613190789663904510054769039698648521737239787470848000000

/-- The residues of `AT(11)` modulo the five primary primes. -/
def primary11 : List (ℕ × ℤ) :=
  [(2147483647, 694868953), (2147483629, 1052156275), (2147483587, 855835292), (2147483579, 41383416),
   (2147483563, 1384719003)]

/-- The residues of `AT(12)` modulo the six primary primes. -/
def primary12 : List (ℕ × ℤ) :=
  [(2147483647, 1196444504), (2147483629, 1659161541), (2147483587, 194899013), (2147483579, 735933136),
   (2147483563, 1741066308), (2147483549, 1569281106)]

/-- The residues of `AT(13)` modulo the seven primary primes. -/
def primary13 : List (ℕ × ℤ) :=
  [(2147483647, 503708491), (2147483629, 853370109), (2147483587, 287368917), (2147483579, 1998815605),
   (2147483563, 2028304156), (2147483549, 479792800), (2147483543, 915947306)]

/-- The residues of `AT(14)` modulo all nine primes. -/
def primary14 : List (ℕ × ℤ) :=
  [(2147483647, 1360667029), (2147483629, 297801359), (2147483587, 825915423), (2147483579, 821147988),
   (2147483563, 2059893649), (2147483549, 1595452145), (2147483543, 281166508), (2147483497, 15711104),
   (2147483489, 1587126641)]

/-- The residues of `AT(15)` modulo all fifteen primes. -/
def primary15 : List (ℕ × ℤ) :=
  [(65521, 55059), (65519, 45355), (65497, 24968), (65479, 3698), (65449, 11283), (65447, 57234),
   (65437, 31945), (65423, 31354), (65419, 51825), (65413, 20172), (65407, 36939), (65393, 48311),
   (65381, 40374), (65371, 7552), (65357, 35048)]

/-- The residues of `AT(16)` modulo the seventeen primary primes. -/
def primary16 : List (ℕ × ℤ) :=
  [(65521, 53312), (65519, 36755), (65497, 52434), (65479, 42299), (65449, 43059), (65447, 55866),
   (65437, 5229), (65423, 30732), (65419, 41241), (65413, 32285), (65407, 47506), (65393, 28087),
   (65381, 23638), (65371, 44865), (65357, 42408), (65353, 5455), (65327, 39127)]

/-- The known divisor of `AT(15)` (Corollary 2.5). -/
def d15 : ℕ := 2 ^ 47 * 3 ^ 12 * 5 ^ 3 * 7

/-- The known divisor `d_16` of `AT(16)` (Corollary 2.5). -/
def d16 : ℕ := 2 ^ 53 * 3 ^ 10 * 5 * 7 * 11 * 13

/-- `β(s, r) = ∏_{i=1}^s (r+i-1)!/(i-1)!` of Lemma 2.7 (each factor is an integer). -/
def beta (s r : ℕ) : ℕ := ∏ i ∈ range s, (r + i)! / i !

/-- The half-size bound `β(r, 2r) = ∏_{i=1}^r (2r+i-1)!/(i-1)!` of Lemma 2.7 for `n = 2r`. -/
def halfSizeBoundNat (r : ℕ) : ℕ := beta r (2 * r)

/-- `∏_{i=1}^8 (15+i)!/(i-1)! / (16! 15!)`, an integer. -/
def halfBound16 : ℕ := halfSizeBoundNat 8 / (16 ! * 15 !)

/-! ## The reconstructions -/

/-- **`n = 11`.** An integer with the five primary residues of `AT(11)` and `|x| ≤ 2^126` is `AT(11)`. -/
theorem reconstruction11 (x : ℤ) (hx : HasResidues primary11 x) (hB : |x| ≤ 2 ^ 126) : x = value11 :=
  eq_of_residues (d := 1) (by decide) (by decide) hx (by decide) (one_dvd _) (one_dvd _) hB
    (by norm_num [value11]) (by norm_num [modulus, primary11])

/-- The control residue of `AT(11)` modulo `2147483549`. -/
theorem value11_control : value11 ≡ 1583166140 [ZMOD 2147483549] := by decide

/-- **`n = 12`.** An integer with the six primary residues of `AT(12)` and `|x| ≤ 2^163` is `AT(12)`. -/
theorem reconstruction12 (x : ℤ) (hx : HasResidues primary12 x) (hB : |x| ≤ 2 ^ 163) : x = value12 :=
  eq_of_residues (d := 1) (by decide) (by decide) hx (by decide) (one_dvd _) (one_dvd _) hB
    (by norm_num [value12]) (by norm_num [modulus, primary12])

/-- The control residue of `AT(12)` modulo `2147483543`. -/
theorem value12_control : value12 ≡ 929478299 [ZMOD 2147483543] := by decide

/-- **`n = 13`.** An integer with the seven primary residues of `AT(13)` and `|x| ≤ 2^207` is `AT(13)`. -/
theorem reconstruction13 (x : ℤ) (hx : HasResidues primary13 x) (hB : |x| ≤ 2 ^ 207) : x = value13 :=
  eq_of_residues (d := 1) (by decide) (by decide) hx (by decide) (one_dvd _) (one_dvd _) hB
    (by norm_num [value13]) (by norm_num [modulus, primary13])

/-- The control residue of `AT(13)` modulo `2147483497`. -/
theorem value13_control : value13 ≡ 1759068325 [ZMOD 2147483497] := by decide

/-- **`n = 14`.** An integer with the nine residues of `AT(14)` and `|x| ≤ 2^256` is `AT(14)`. -/
theorem reconstruction14 (x : ℤ) (hx : HasResidues primary14 x) (hB : |x| ≤ 2 ^ 256) : x = value14 :=
  eq_of_residues (d := 1) (by decide) (by decide) hx (by decide) (one_dvd _) (one_dvd _) hB
    (by norm_num [value14]) (by norm_num [modulus, primary14])

set_option exponentiation.threshold 512 in
/-- **`n = 15`.** An integer with the fifteen residues of `AT(15)`, divisible by `2^47 3^12 5^3 7` and with
`|x| ≤ 2^312`, is `AT(15)`. -/
theorem reconstruction15 (x : ℤ) (hx : HasResidues primary15 x) (hd : (d15 : ℤ) ∣ x) (hB : |x| ≤ 2 ^ 312) :
    x = value15 :=
  eq_of_residues (by decide) (by decide) hx (by decide) hd (by decide) hB
    (by norm_num [value15]) (by norm_num [modulus, primary15, d15])

/-- **`n = 16`.** An integer with the seventeen primary residues of `AT(16)`, divisible by `d_16` and with
`|x| ≤ ∏_{i=1}^8 (15+i)!/(i-1)! / (16! 15!)`, is `AT(16)`. -/
theorem reconstruction16 (x : ℤ) (hx : HasResidues primary16 x) (hd : (d16 : ℤ) ∣ x)
    (hB : |x| ≤ halfBound16) : x = value16 :=
  eq_of_residues (by decide) (by decide) hx (by decide) hd (by decide) hB
    (by rw [abs_le]; constructor <;> decide) (by decide)

/-- The control residue of `AT(16)` modulo `65323`. -/
theorem value16_control : value16 ≡ 61050 [ZMOD 65323] := by decide

/-! ## The values of `AT(n)` -/

/-- **Lemma 2.7**, as a proposition: for a `k × k` matrix `M` with entries in `{0, 1}` and all row sums `r`, and
`k = k_1 + k_2` with `k_1, k_2 ≥ 1`, `c_r(M)^2 ≤ β(k_1, r) β(k_2, r)`. It is proved as `halfSizeLemma` in
`AlonTarsiConstants.HalfSize`; in this file and in `AlonTarsiConstants.Bounds` it enters as a hypothesis. -/
def HalfSizeLemma : Prop :=
  ∀ (k₁ k₂ r : ℕ) (M : Matrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) ℕ), 1 ≤ k₁ → 1 ≤ k₂ → (∀ i j, M i j ≤ 1) →
    (∀ i, ∑ j, M i j = r) → detCoeff r M ^ 2 ≤ (beta k₁ r : ℤ) * beta k₂ r

/-- The special case `M = J_n`, `n = 2r`, `k_1 = k_2 = r` of Lemma 2.7: `|c_n(J_n)| ≤ β(r, n)`. -/
def HalfSizeBound (r : ℕ) : Prop := |detCoeff (2 * r) (allOnes (2 * r))| ≤ (halfSizeBoundNat r : ℤ)

/-- The rows of `J_n - I_n` sum to `n - 1`. -/
lemma JsubI_rowSum (n : ℕ) (i : Fin n) : ∑ j, JsubI n i j = n - 1 := by
  simp only [JsubI, Matrix.of_apply, sum_ite, sum_const_zero, sum_const, smul_eq_mul, mul_one, zero_add]
  rw [filter_not, card_sdiff_of_subset (filter_subset _ _)]
  simp [filter_eq]

/-- Lemma 2.7 contains the old half-size statement for `n = 16`: `|c_16(J_16)| ≤ β(8, 16)`. -/
theorem halfSizeBound8_of_lemma (h : HalfSizeLemma) : HalfSizeBound 8 := by
  have h1 := h 8 8 16 (allOnes (8 + 8)) (by norm_num) (by norm_num) (fun i j => by simp [allOnes])
    (fun i => by simp [allOnes])
  change |detCoeff 16 (allOnes 16)| ≤ (beta 8 16 : ℤ)
  exact abs_le_of_sq_le_sq (by rw [sq (beta 8 16 : ℤ)]; exact h1) (by positivity)

/-- Lemma 2.7 for `M = J_15 - I_15`, `k_1 = 7`, `k_2 = 8`, `r = 14`, with Lemma 2.1 (1):
`(14! AT(15))^2 ≤ β(7, 14) β(8, 14)`, that is `|AT(15)| ≤ 2^305.2`. -/
theorem sq_AT15_le (h : HalfSizeLemma) :
    ((14 ! : ℤ) * alonTarsiConstant 15) ^ 2 ≤ (beta 7 14 : ℤ) * beta 8 14 := by
  have h1 := h 7 8 14 (JsubI (7 + 8)) (by norm_num) (by norm_num)
    (fun i j => by simp only [JsubI, Matrix.of_apply]; split_ifs <;> omega) (fun i => JsubI_rowSum 15 i)
  have h2 := detCoeff_JsubI 15
  change detCoeff 14 (JsubI 15) = _ at h2
  change detCoeff 14 (JsubI 15) ^ 2 ≤ _ at h1
  rw [h2] at h1
  have e : ((-1 : ℤ) ^ (15 : ℕ).choose 2 * (15 - 1)! * alonTarsiConstant 15) ^ 2 =
      ((14 ! : ℤ) * alonTarsiConstant 15) ^ 2 := by
    rw [show (15 : ℕ) - 1 = 14 from rfl, mul_assoc, mul_pow, ← pow_mul, Even.neg_one_pow (by decide), one_mul]
  rw [e] at h1
  exact h1

/-- Lemma 2.7 and Lemma 2.1 (2) give `|AT(16)| ≤ ∏_{i=1}^8 (15+i)!/(i-1)! / (16! 15!)`. -/
theorem abs_AT16_le (h : HalfSizeBound 8) : |alonTarsiConstant 16| ≤ (halfBound16 : ℤ) := by
  change |detCoeff 16 (allOnes 16)| ≤ _ at h
  rw [detCoeff_J 16 (by decide)] at h
  have hpos : (0 : ℤ) < 16 ! * 15 ! := by positivity
  have h' : (16 ! * 15 ! : ℤ) * |alonTarsiConstant 16| ≤ halfSizeBoundNat 8 := by
    have e : |(-1 : ℤ) ^ (16 : ℕ).choose 2 * 16 ! * 15 ! * alonTarsiConstant 16| =
        (16 ! * 15 ! : ℤ) * |alonTarsiConstant 16| := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℤ) < 16 !), abs_of_pos (by positivity : (0 : ℤ) < 15 !)]
    rw [← e]; exact h
  rw [halfBound16, Int.natCast_div, Int.le_ediv_iff_mul_le (by positivity)]
  push_cast
  linarith

/-- **Theorem 1.1, `n = 11`, given the computation.** If `AT(11)` has the five primary residues and
`|AT(11)| ≤ 2^126` (Lemma 2.6 gives `2^125.3`), then `AT(11) = 9904985329671708711321600`. -/
theorem alonTarsiConstant_11 (hres : HasResidues primary11 (alonTarsiConstant 11))
    (hB : |alonTarsiConstant 11| ≤ 2 ^ 126) : alonTarsiConstant 11 = value11 :=
  reconstruction11 _ hres hB

/-- **Theorem 1.1, `n = 12`, given the computation.** -/
theorem alonTarsiConstant_12 (hres : HasResidues primary12 (alonTarsiConstant 12))
    (hB : |alonTarsiConstant 12| ≤ 2 ^ 163) : alonTarsiConstant 12 = value12 :=
  reconstruction12 _ hres hB

/-- **Theorem 1.1, `n = 13`, given the computation.** -/
theorem alonTarsiConstant_13 (hres : HasResidues primary13 (alonTarsiConstant 13))
    (hB : |alonTarsiConstant 13| ≤ 2 ^ 207) : alonTarsiConstant 13 = value13 :=
  reconstruction13 _ hres hB

/-- **Theorem 1.1, `n = 14`, given the computation.** -/
theorem alonTarsiConstant_14 (hres : HasResidues primary14 (alonTarsiConstant 14))
    (hB : |alonTarsiConstant 14| ≤ 2 ^ 256) : alonTarsiConstant 14 = value14 :=
  reconstruction14 _ hres hB

/-- **Theorem 1.1, `n = 15`, given the computation.** The divisor `2^47 3^12 5^3 7` is Corollary 2.5. -/
theorem alonTarsiConstant_15 (hres : HasResidues primary15 (alonTarsiConstant 15))
    (hB : |alonTarsiConstant 15| ≤ 2 ^ 312) : alonTarsiConstant 15 = value15 :=
  reconstruction15 _ hres (by have := two_pow_mul_dvd_AT15; norm_num [d15] at this ⊢; exact this) hB

/-- **Theorem 1.1, `n = 16`, given the computation.** The divisor `2^53 3^10` is Corollary 2.5, the factor
`5 · 7 · 11 · 13` is the theorem of Stones and Wanless, and the bound is Lemma 2.7 with Lemma 2.1 (2). -/
theorem alonTarsiConstant_16 (hres : HasResidues primary16 (alonTarsiConstant 16)) (hSW : StonesWanless16)
    (hHalf : HalfSizeBound 8) : alonTarsiConstant 16 = value16 :=
  reconstruction16 _ hres (by have := d16_dvd_AT16 hSW; norm_num [d16] at this ⊢; exact this)
    (abs_AT16_le hHalf)

/-! ## `AT(15)` as in the paper: fourteen primes, the divisor, Berndsen's congruence and Lemma 2.7 -/

/-- The residues of `AT(15)` modulo the fourteen primes used in the paper (all computed primes except `65357`). -/
def primary15b : List (ℕ × ℤ) :=
  [(65521, 55059), (65519, 45355), (65497, 24968), (65479, 3698), (65449, 11283), (65447, 57234),
   (65437, 31945), (65423, 31354), (65419, 51825), (65413, 20172), (65407, 36939), (65393, 48311),
   (65381, 40374), (65371, 7552)]

/-- The fourteen residues together with `AT(15) ≡ 65 (mod 13^2)`. -/
def primary15paper : List (ℕ × ℤ) := primary15b ++ [(169, 65)]

/-- Uniqueness under a bound on `(c x)^2`: if `m > 0` divides `x - y`, `(c x)^2 ≤ B`, `(c y)^2 ≤ B` and
`4 B < (m c)^2`, then `x = y`. -/
theorem eq_of_dvd_sub_sq {m x y c B : ℤ} (hm : 0 < m) (h : m ∣ x - y) (hx : (c * x) ^ 2 ≤ B)
    (hy : (c * y) ^ 2 ≤ B) (hB : 4 * B < (m * c) ^ 2) : x = y := by
  by_contra hne
  have hne' : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hne)
  have h1 : m ≤ |x - y| := Int.le_of_dvd hne' ((dvd_abs _ _).2 h)
  have h2 : m ^ 2 ≤ (x - y) ^ 2 := by rw [← sq_abs (x - y)]; exact pow_le_pow_left₀ hm.le h1 2
  have h3 : (m * c) ^ 2 ≤ (c * (x - y)) ^ 2 := by
    rw [mul_pow, mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg c)
  nlinarith [sq_nonneg (c * x + c * y)]

/-- **`n = 15`, as in the paper.** An integer `x` with the fourteen residues, `x ≡ 65 (mod 13^2)`, divisible by
`2^47 3^12 5^3 7` and with `(14! x)^2 ≤ β(7, 14) β(8, 14)` (the bound of Lemma 2.7 through Lemma 2.1 (1)) is
`AT(15)`. The margin is about one bit: `4 β(7, 14) β(8, 14) < (13^2 d_15 14! ∏ p)^2`. -/
theorem reconstruction15_paper (x : ℤ) (hx : HasResidues primary15paper x) (hd : (d15 : ℤ) ∣ x)
    (hB : ((14 ! : ℤ) * x) ^ 2 ≤ (beta 7 14 : ℤ) * beta 8 14) : x = value15 := by
  have hc : (primary15paper.map Prod.fst).Pairwise Nat.Coprime := by decide
  have hdm : Nat.Coprime d15 (modulus primary15paper) := by decide
  have hdiv := (Nat.isCoprime_iff_coprime.2 hdm).mul_dvd (dvd_sub hd (by decide : (d15 : ℤ) ∣ value15))
    (prod_dvd_sub_of_residues primary15paper hc hx (by decide))
  refine eq_of_dvd_sub_sq (by decide) hdiv hB (by decide +kernel) (by decide +kernel)

/-- The control residue of `AT(15)` modulo `65357`, not used in `reconstruction15_paper`. -/
theorem value15_control : value15 ≡ 35048 [ZMOD 65357] := by decide

/-- Berndsen's congruence [Berndsen, Theorem 2.25] for `p = 13`: `13 ∣ AT(15)` and `AT(15) / 13 ≡ 5 (mod 13)`.
Used as a hypothesis. -/
def Berndsen15 : Prop := (13 : ℤ) ∣ alonTarsiConstant 15 ∧ alonTarsiConstant 15 / 13 ≡ 5 [ZMOD 13]

lemma AT15_modEq_of_berndsen (h : Berndsen15) : alonTarsiConstant 15 ≡ 65 [ZMOD 169] := by
  obtain ⟨⟨q, hq⟩, h2⟩ := h
  rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)] at h2
  rw [hq]
  rw [show (169 : ℤ) = 13 * 13 by norm_num]
  have h3 := Int.ModEq.mul_left' (c := 13) h2
  simpa using h3

/-- **Theorem 1.1, `n = 15`, as in the paper**: given the fourteen residues of the computation, Berndsen's
congruence and Lemma 2.7 (as a hypothesis; see `alonTarsiConstant_15_paper` for the version without it),
`AT(15) = -3995849544144290115745505286477796810240248915853049856000000`. -/
theorem alonTarsiConstant_15_of_lemma (hres : HasResidues primary15b (alonTarsiConstant 15)) (hBe : Berndsen15)
    (hL : HalfSizeLemma) : alonTarsiConstant 15 = value15 := by
  refine reconstruction15_paper _ (fun q hq => ?_) ?_ (sq_AT15_le hL)
  · rcases List.mem_append.1 hq with h | h
    · exact hres q h
    · rw [List.mem_singleton] at h; subst h; exact AT15_modEq_of_berndsen hBe
  · have := two_pow_mul_dvd_AT15; norm_num [d15] at this ⊢; exact this

end AlonTarsiConstants
