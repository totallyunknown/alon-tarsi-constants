/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# The permanent of a unitary matrix

For a unitary matrix `U` one has `|per U| ≤ 1`. This is one ingredient of the proof of Lemma 2.7 of the paper
(`|κ| ≤ 1` for `κ = ∫ per(g)^n dg`). The paper argues with the symmetric power of `ℂ^r`; here we use an averaging
formula instead.

* `permanent_average` (a finite form of Glynn's formula): with `ω` a primitive `m`-th root of unity, `m > n`, and
  `z_i = ω^(k_i)`, `m^n per A = ∑_k (∏_i z_i^(m-1)) ∏_j ∑_i z_i A_ij`. Expanding the product over `j` gives
  `∑_f ∏_j A_(f j, j) ∏_i z_i^(m - 1 + c_f(i))` with `c_f(i) = #f⁻¹(i)`, and the average over `k_i` of
  `ω^(k_i (m - 1 + c))` is `1` if `c = 1` and `0` otherwise, because `0 ≤ c ≤ n < m`. So only the bijections `f`
  survive.
* `abs_permanent_le_one`: for unitary `U` the vector `w = (∑_i z_i U_ij)_j` has `∑_j |w_j|^2 = ∑_i |z_i|^2 = n`, so
  `∏_j |w_j| ≤ 1` by the inequality of arithmetic and geometric means, and every term of the average has absolute
  value at most `1`.
* `norm_permanent_submatrix_le_one`: the same for a principal submatrix `U_R` of a unitary `U` (a contraction);
  extending `z` by zero, `∑_(j ∈ R) |w_j|^2 ≤ ∑_i |z_i|^2 = |R|`.
-/

namespace AlonTarsiConstants

open Finset Complex

/-- `∑_(a < m) (ω^e)^a` is `m` if `m ∣ e` and `0` otherwise. -/
lemma sum_root_pow {m : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω m) (e : ℕ) :
    ∑ a ∈ range m, (ω ^ e) ^ a = if m ∣ e then (m : ℂ) else 0 := by
  split_ifs with h
  · rw [(hω.pow_eq_one_iff_dvd e).2 h]; simp
  · have h1 : ω ^ e ≠ 1 := fun h' => h ((hω.pow_eq_one_iff_dvd e).1 h')
    have h2 : (ω ^ e) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    rw [geom_sum_eq h1, h2, sub_self, zero_div]

variable {n m : ℕ} {ω : ℂ}

/-- `c_f(i)`: the number of `j` with `f j = i`. -/
def fiberCard (f : Fin n → Fin n) (i : Fin n) : ℕ := (univ.filter fun j => f j = i).card

lemma prod_comp_fiberCard {M : Type*} [CommMonoid M] (f : Fin n → Fin n) (g : Fin n → M) :
    ∏ j, g (f j) = ∏ i, g i ^ fiberCard f i := by
  rw [← prod_fiberwise_of_maps_to' (s := univ) (t := univ) (g := f) (fun _ _ => mem_univ _) g]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_const]; rfl

/-- The average of `ω^(a (m - 1 + c))` over `a` is `[c = 1]`, for `c ≤ n < m`. -/
lemma sum_root_shift (hω : IsPrimitiveRoot ω m) (hm : 2 ≤ m) (hnm : n < m) {c : ℕ} (hc : c ≤ n) :
    ∑ a : Fin m, (ω ^ (a : ℕ)) ^ (m - 1 + c) = if c = 1 then (m : ℂ) else 0 := by
  simp_rw [← pow_mul, mul_comm _ (m - 1 + c), pow_mul]
  rw [Fin.sum_univ_eq_sum_range (fun a => (ω ^ (m - 1 + c)) ^ a), sum_root_pow hω]
  congr 1
  apply propext
  constructor
  · rintro ⟨q, hq⟩
    rcases q with _ | _ | q
    · omega
    · omega
    · have : 2 * m ≤ m * (q + 1 + 1) := by nlinarith
      omega
  · rintro rfl; exact ⟨1, by omega⟩

/-- `∀ i, c_f(i) = 1` iff `f` is a bijection. -/
lemma fiberCard_eq_one_iff (f : Fin n → Fin n) : (∀ i, fiberCard f i = 1) ↔ Function.Bijective f := by
  constructor
  · intro h
    have hs : Function.Surjective f := fun i => by
      obtain ⟨j, hj⟩ := card_pos.1 (show 0 < (univ.filter fun j => f j = i).card from by
        have := h i; unfold fiberCard at this; omega)
      exact ⟨j, (mem_filter.1 hj).2⟩
    exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩
  · intro hb i
    obtain ⟨j0, hj0⟩ := hb.2 i
    rw [fiberCard, card_eq_one]
    refine ⟨j0, ?_⟩
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => hb.1 (h.trans hj0.symm), fun h => h ▸ hj0⟩

/-- **Averaging formula** (a finite form of Glynn's formula): for a primitive `m`-th root of unity `ω` with `n < m`,
`m^n per A = ∑_k (∏_i z_i^(m-1)) ∏_j ∑_i z_i A_ij` with `z_i = ω^(k_i)`. -/
theorem permanent_average (hω : IsPrimitiveRoot ω m) (hm : 2 ≤ m) (hnm : n < m) (A : Matrix (Fin n) (Fin n) ℂ) :
    (m : ℂ) ^ n * A.permanent = ∑ k : Fin n → Fin m,
      (∏ i, (ω ^ (k i : ℕ)) ^ (m - 1)) * ∏ j, ∑ i, ω ^ (k i : ℕ) * A i j := by
  classical
  -- expand the product over the columns
  have h1 : ∀ k : Fin n → Fin m, (∏ i, (ω ^ (k i : ℕ)) ^ (m - 1)) * ∏ j, ∑ i, ω ^ (k i : ℕ) * A i j =
      ∑ f : Fin n → Fin n, (∏ j, A (f j) j) * ∏ i, (ω ^ (k i : ℕ)) ^ (m - 1 + fiberCard f i) := fun k => by
    rw [Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [prod_mul_distrib, prod_comp_fiberCard f (fun i => ω ^ (k i : ℕ))]
    simp only [pow_add, prod_mul_distrib]
    ring
  simp only [h1]
  rw [sum_comm]
  -- average over `k`
  have h2 : ∀ f : Fin n → Fin n, ∑ k : Fin n → Fin m, (∏ j, A (f j) j) *
      ∏ i, (ω ^ (k i : ℕ)) ^ (m - 1 + fiberCard f i) =
        (∏ j, A (f j) j) * if Function.Bijective f then (m : ℂ) ^ n else 0 := fun f => by
    rw [← mul_sum, ← Fintype.prod_sum (fun (i : Fin n) (a : Fin m) => (ω ^ (a : ℕ)) ^ (m - 1 + fiberCard f i))]
    congr 1
    have hc : ∀ i, fiberCard f i ≤ n := fun i => (card_filter_le _ _).trans (by simp)
    simp only [sum_root_shift hω hm hnm (hc _)]
    split_ifs with hb
    · rw [prod_congr rfl fun i _ => ite_eq_left ((fiberCard_eq_one_iff f).2 hb i)]; simp
    · rw [← fiberCard_eq_one_iff] at hb
      simp only [not_forall] at hb
      obtain ⟨i, hi⟩ := hb
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  simp only [h2, mul_ite, mul_zero]
  rw [← sum_filter, Matrix.permanent, mul_sum]
  refine (sum_nbij' (fun σ : Equiv.Perm (Fin n) => (⇑σ : Fin n → Fin n))
    (fun f => if hf : Function.Bijective f then Equiv.ofBijective f hf else (1 : Equiv.Perm (Fin n)))
    (fun σ _ => mem_filter.2 ⟨mem_univ _, σ.bijective⟩) (fun f _ => mem_univ _) (fun σ _ => ?_) (fun f hf => ?_)
    (fun σ _ => by ring))
  · simp only [σ.bijective, dite_true]; ext; rfl
  · have hb : Function.Bijective f := by simpa using hf
    simp only [hb, dite_true]; rfl

/-- For a unitary `U`, the vector `w_j = ∑_i z_i U_ij` has `∑_j |w_j|^2 = ∑_i |z_i|^2`. -/
lemma sum_norm_sq_unitary {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (z : Fin n → ℂ) : ∑ j, ‖∑ i, z i * U i j‖ ^ 2 = ∑ i, ‖z i‖ ^ 2 := by
  have hUU := congrFun₂ (Matrix.mem_unitaryGroup_iff.1 hU)
  have key : ∑ j, (∑ i, z i * U i j) * (starRingEnd ℂ) (∑ i, z i * U i j) =
      ∑ i, z i * (starRingEnd ℂ) (z i) := by
    calc ∑ j, (∑ i, z i * U i j) * (starRingEnd ℂ) (∑ i, z i * U i j)
        = ∑ j, ∑ a, ∑ b, z a * (starRingEnd ℂ) (z b) * (U a j * star (U b j)) := by
          refine sum_congr rfl fun j _ => ?_
          rw [map_sum, sum_mul]
          refine sum_congr rfl fun a _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun b _ => ?_
          simp only [map_mul, RCLike.star_def]
          ring
      _ = ∑ a, ∑ j, ∑ b, z a * (starRingEnd ℂ) (z b) * (U a j * star (U b j)) := sum_comm
      _ = ∑ a, ∑ b, ∑ j, z a * (starRingEnd ℂ) (z b) * (U a j * star (U b j)) :=
          sum_congr rfl fun a _ => sum_comm
      _ = ∑ a, ∑ b, z a * (starRingEnd ℂ) (z b) * (U * star U) a b := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          rw [← mul_sum, Matrix.mul_apply]
          rfl
      _ = ∑ i, z i * (starRingEnd ℂ) (z i) := by
          refine sum_congr rfl fun i _ => ?_
          rw [sum_eq_single i]
          · rw [hUU, Matrix.one_apply_eq, mul_one]
          · intro i' _ hi; rw [hUU, Matrix.one_apply_ne (Ne.symm hi), mul_zero]
          · simp
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at key
  exact_mod_cast key

/-- If `∑_j a_j ≤ n` for `n` nonnegative reals, then `∏_j a_j ≤ 1` (arithmetic and geometric means). -/
lemma prod_le_one_of_sum_le {a : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j) (hsum : ∑ j, a j ≤ n) : ∏ j, a j ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean_weighted (s := univ) (fun _ => (n : ℝ)⁻¹) a
    (fun _ _ => by positivity) (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
    (fun j _ => ha j)
  rw [Real.finsetProd_rpow _ _ (fun j _ => ha j), ← mul_sum] at h
  have h2 : (n : ℝ)⁻¹ * ∑ j, a j ≤ 1 := by
    rw [inv_mul_le_iff₀ hn', mul_one]; exact hsum
  replace h := h.trans h2
  have h0 : 0 ≤ ∏ j, a j := prod_nonneg fun j _ => ha j
  calc ∏ j, a j = ((∏ j, a j) ^ ((n : ℝ)⁻¹)) ^ n := (Real.rpow_inv_natCast_pow h0 hn.ne').symm
    _ ≤ 1 ^ n := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) h n
    _ = 1 := one_pow n

/-- **`|per U| ≤ 1` for a unitary matrix `U`.** -/
theorem norm_permanent_le_one {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ‖U.permanent‖ ≤ 1 := by
  set m := n + 2
  have hω := Complex.isPrimitiveRoot_exp m (by omega)
  set ω := Complex.exp (2 * Real.pi * Complex.I / m)
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one (by omega)
  have h := permanent_average hω (by omega) (by omega) U
  have hterm : ∀ k : Fin n → Fin m,
      ‖(∏ i, (ω ^ (k i : ℕ)) ^ (m - 1)) * ∏ j, ∑ i, ω ^ (k i : ℕ) * U i j‖ ≤ 1 := fun k => by
    rw [norm_mul, norm_prod, norm_prod]
    simp only [norm_pow, hω1, one_pow, prod_const_one, one_mul]
    have hs := sum_norm_sq_unitary hU (fun i => ω ^ (k i : ℕ))
    simp only [norm_pow, hω1, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
    have hp := prod_le_one_of_sum_le (a := fun j => ‖∑ i, ω ^ (k i : ℕ) * U i j‖ ^ 2) (fun j => by positivity) hs.le
    rw [prod_pow] at hp
    exact (pow_le_one_iff_of_nonneg (prod_nonneg fun j _ => norm_nonneg _) (by norm_num)).1 hp
  have hmpos : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  have h2 : ‖(m : ℂ) ^ n * U.permanent‖ ≤ (m : ℝ) ^ n := by
    rw [h]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun k _ => hterm k).trans ?_
    simp
  rw [norm_mul, norm_pow, Complex.norm_natCast] at h2
  nlinarith [norm_nonneg U.permanent]

/-- **`|per U_R| ≤ 1` for a principal submatrix `U_R` of a unitary matrix `U`** (a contraction). This is the form
needed in the general Lemma 2.7, where `f(U) = ∏_c per(U_(R_c))`. -/
theorem norm_permanent_submatrix_le_one {k : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (e : Fin k ↪ Fin n) : ‖(U.submatrix e e).permanent‖ ≤ 1 := by
  set m := k + 2
  have hω := Complex.isPrimitiveRoot_exp m (by omega)
  set ω := Complex.exp (2 * Real.pi * Complex.I / m)
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one (by omega)
  have h := permanent_average hω (by omega) (by omega) (U.submatrix e e)
  -- extending a vector on `Fin k` by zero
  have hext : ∀ (z : Fin k → ℂ) (b : Fin n),
      ∑ i, z i * U (e i) b = ∑ a, Function.extend e z 0 a * U a b := fun z b => by
    calc ∑ i, z i * U (e i) b = ∑ i, Function.extend e z 0 (e i) * U (e i) b := by
          simp only [e.injective.extend_apply]
      _ = ∑ a ∈ univ.map e, Function.extend e z 0 a * U a b :=
          (sum_map univ e (fun a => Function.extend e z 0 a * U a b)).symm
      _ = ∑ a, Function.extend e z 0 a * U a b := sum_subset (subset_univ _) fun a _ ha => by
          have : ¬∃ i, e i = a := fun ⟨i, hi⟩ => ha (mem_map.2 ⟨i, mem_univ _, hi⟩)
          rw [Function.extend_apply' _ _ _ this, Pi.zero_apply, zero_mul]
  have hnorm : ∀ z : Fin k → ℂ, ∑ a, ‖Function.extend e z 0 a‖ ^ 2 = ∑ i, ‖z i‖ ^ 2 := fun z => by
    calc ∑ a, ‖Function.extend e z 0 a‖ ^ 2 = ∑ a ∈ univ.map e, ‖Function.extend e z 0 a‖ ^ 2 :=
          (sum_subset (subset_univ _) fun a _ ha => by
            have : ¬∃ i, e i = a := fun ⟨i, hi⟩ => ha (mem_map.2 ⟨i, mem_univ _, hi⟩)
            rw [Function.extend_apply' _ _ _ this]; simp).symm
      _ = ∑ i, ‖Function.extend e z 0 (e i)‖ ^ 2 := sum_map univ e _
      _ = ∑ i, ‖z i‖ ^ 2 := by simp only [e.injective.extend_apply]
  have hterm : ∀ kk : Fin k → Fin m,
      ‖(∏ i, (ω ^ (kk i : ℕ)) ^ (m - 1)) * ∏ j, ∑ i, ω ^ (kk i : ℕ) * (U.submatrix e e) i j‖ ≤ 1 := fun kk => by
    rw [norm_mul, norm_prod, norm_prod]
    simp only [norm_pow, hω1, one_pow, prod_const_one, one_mul, Matrix.submatrix_apply]
    set z : Fin k → ℂ := fun i => ω ^ (kk i : ℕ)
    have hs : ∑ j, ‖∑ i, z i * U (e i) (e j)‖ ^ 2 ≤ k := by
      calc ∑ j, ‖∑ i, z i * U (e i) (e j)‖ ^ 2 = ∑ b ∈ univ.map e, ‖∑ i, z i * U (e i) b‖ ^ 2 := by
            rw [sum_map]
        _ ≤ ∑ b, ‖∑ i, z i * U (e i) b‖ ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
        _ = ∑ b, ‖∑ a, Function.extend e z 0 a * U a b‖ ^ 2 := by simp only [hext]
        _ = ∑ i, ‖z i‖ ^ 2 := by rw [sum_norm_sq_unitary hU, hnorm]
        _ = k := by simp [z, hω1]
    have hp := prod_le_one_of_sum_le (a := fun j => ‖∑ i, z i * U (e i) (e j)‖ ^ 2) (fun j => by positivity) hs
    rw [prod_pow] at hp
    exact (pow_le_one_iff_of_nonneg (prod_nonneg fun j _ => norm_nonneg _) (by norm_num)).1 hp
  have h2 : ‖(m : ℂ) ^ k * (U.submatrix e e).permanent‖ ≤ (m : ℝ) ^ k := by
    rw [h]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun kk _ => hterm kk).trans ?_
    simp
  rw [norm_mul, norm_pow, Complex.norm_natCast] at h2
  have hmpos : (0 : ℝ) < (m : ℝ) ^ k := by positivity
  nlinarith [norm_nonneg (U.submatrix e e).permanent]

end AlonTarsiConstants
