/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiConstants.Reconstruction
import AlonTarsiConstants.Bregman

/-!
# The Brègman bound (Lemma 2.6)

Brègman's theorem says that the permanent of a `(0,1)`-matrix with row sums `r_i` is at most
`∏_i (r_i!)^(1/r_i)` [L. M. Brègman, Soviet Math. Dokl. 14 (1973); see Stones, Section 3]. The statement for matrices is
`BregmanTheorem`; it is proved in `bregmanTheorem` from Schrijver's proof in `AlonTarsiConstants.Bregman`.

* `abs_detCoeff_le_decompCount`: `|c_r(M)|` is at most the number of ordered decompositions of `M` into `r`
  permutation matrices (equation (2.1)).
* `decompCount_succ`: choosing the first permutation matrix `P_σ ≤ M` leaves a decomposition of `M - P_σ`, and the
  number of choices is the permanent of `M` (`permanent_eq_card`).
* `abs_detCoeff_le_bregman` (**Lemma 2.6**): for a `(0,1)`-matrix `M` with all row sums `r`,
  `|c_r(M)| ≤ ∏_{t=1}^r (t!)^(k/t)`.
* `abs_AT_le_bregman`: `|AT(n)| ≤ ∏_{t=1}^{n-1} (t!)^(n/t) / (n-1)!` (Lemma 2.1 (1)); for even `n` this is the same
  number as `∏_{t=1}^{n} (t!)^(n/t) / (n! (n-1)!)` of the paper, and `abs_AT_le_bregman_even` proves that form
  through Lemma 2.1 (2).
* `abs_AT11_le`, …, `abs_AT15_le`: the bound is at most `2^126, 2^163, 2^207, 2^256, 2^312` for `n = 11, …, 15`, by
  rational upper bounds `a_t / 2^12 ≥ (t!)^(1/t)` checked with `decide`.
* `alonTarsiConstant_11_eq`, …, `alonTarsiConstant_15_eq` (**Theorem 1.1**): the values of `AT(11)` to `AT(15)`,
  given only the residues of the computation; `alonTarsiConstant_16_of_halfSize` for `AT(16)`, given the residues,
  the theorem of Stones and Wanless and Lemma 2.7.
-/

namespace AlonTarsiConstants

open Finset Equiv
open scoped Nat

variable {k : ℕ}

/-- **Brègman's theorem** (statement): the permanent of a `(0,1)`-matrix with row sums `r_i` is at most
`∏_i (r_i!)^(1/r_i)`. -/
def BregmanTheorem : Prop :=
  ∀ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℕ), (∀ i j, A i j ≤ 1) →
    (A.permanent : ℝ) ≤ ∏ i, (((∑ j, A i j)! : ℕ) : ℝ) ^ ((1 : ℝ) / (∑ j, A i j : ℕ))

/-- The relation `A a b = 1` of a matrix. -/
def oneRel (A : Matrix (Fin k) (Fin k) ℕ) (a b : Fin k) : Prop := A a b = 1

instance (A : Matrix (Fin k) (Fin k) ℕ) : DecidableRel (oneRel A) := fun a b => Nat.decEq (A a b) 1

/-- The permanent of a `(0,1)`-matrix counts the bijections `τ` with `A a (τ a) = 1` for all `a`. -/
lemma permanent_eq_card_perms (A : Matrix (Fin k) (Fin k) ℕ) (h01 : ∀ i j, A i j ≤ 1) :
    A.permanent = (Bregman.perms (oneRel A)).card := by
  classical
  have h1 : A.permanent = (univ.filter fun σ : Perm (Fin k) => ∀ i, A (σ i) i = 1).card := by
    rw [Matrix.permanent, card_filter]
    refine sum_congr rfl fun σ _ => ?_
    by_cases h : ∀ i, A (σ i) i = 1
    · rw [ite_eq_left h]; exact prod_eq_one fun i _ => h i
    · rw [ite_eq_right h]
      simp only [not_forall] at h
      obtain ⟨i, hi⟩ := h
      exact prod_eq_zero (mem_univ i) (by have := h01 (σ i) i; omega)
  rw [h1]
  refine card_bij (fun σ _ => σ⁻¹) (fun σ hσ => ?_) (fun σ _ τ _ h => inv_injective h) (fun τ hτ => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hσ
    rw [Bregman.mem_perms]
    intro a
    have := hσ (σ⁻¹ a)
    simpa [oneRel] using this
  · rw [Bregman.mem_perms] at hτ
    refine ⟨τ⁻¹, ?_, inv_inv τ⟩
    simp only [mem_filter, mem_univ, true_and]
    intro i
    have := hτ (τ⁻¹ i)
    simpa [oneRel] using this

/-- **Brègman's theorem** for `(0,1)`-matrices (from `Bregman.log_card_perms_le`). -/
theorem bregmanTheorem : BregmanTheorem := by
  intro k A h01
  classical
  rw [permanent_eq_card_perms A h01]
  set R := oneRel A
  have hrow : ∀ i, Bregman.rowCount R i = ∑ j, A i j := fun i => by
    rw [Bregman.rowCount, card_filter]
    refine sum_congr rfl fun j _ => ?_
    have := h01 i j
    by_cases h : A i j = 1
    · simp [oneRel, h]
    · simp only [oneRel, h, ite_false]; omega
  rcases Nat.eq_zero_or_pos (Bregman.perms R).card with h0 | hP
  · rw [h0, Nat.cast_zero]
    exact prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
  · have hlog := Bregman.log_card_perms_le k R (Fintype.card_fin k) hP
    have hpos : (0 : ℝ) < (Bregman.perms R).card := by exact_mod_cast hP
    calc ((Bregman.perms R).card : ℝ) = Real.exp (Real.log (Bregman.perms R).card) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (∑ i, Bregman.phi (Bregman.rowCount R i)) := Real.exp_le_exp.2 hlog
      _ = ∏ i, Real.exp (Bregman.phi (Bregman.rowCount R i)) := Real.exp_sum _ _
      _ = ∏ i, (((∑ j, A i j)! : ℕ) : ℝ) ^ ((1 : ℝ) / (∑ j, A i j : ℕ)) := by
        refine prod_congr rfl fun i _ => ?_
        rw [hrow, Real.rpow_def_of_pos (by positivity), Bregman.phi, div_eq_mul_one_div]

/-- The number of ordered decompositions of `M` into `r` permutation matrices. -/
noncomputable def decompCount (r : ℕ) (M : Matrix (Fin k) (Fin k) ℕ) : ℕ :=
  (univ.filter fun τ : Fin r → Perm (Fin k) => ∑ s, permExp (τ s) = expOf M).card

/-- `|c_r(M)|` is at most the number of ordered decompositions of `M` into `r` permutation matrices. -/
theorem abs_detCoeff_le_decompCount (r : ℕ) (M : Matrix (Fin k) (Fin k) ℕ) :
    |detCoeff r M| ≤ decompCount r M := by
  classical
  rw [detCoeff_eq_sum, decompCount, card_filter]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun τ _ => ?_)
  split_ifs
  · rw [abs_prod]
    exact le_of_eq (prod_eq_one fun s _ => by
      rcases Int.units_eq_one_or (Perm.sign (τ s)) with h | h <;> simp [sgn, h])
  · simp

/-- `M - P_σ`. -/
def subPerm (M : Matrix (Fin k) (Fin k) ℕ) (σ : Perm (Fin k)) : Matrix (Fin k) (Fin k) ℕ :=
  Matrix.of fun a b => M a b - if σ b = a then 1 else 0

lemma expOf_subPerm (M : Matrix (Fin k) (Fin k) ℕ) (σ : Perm (Fin k)) :
    expOf (subPerm M σ) = expOf M - permExp σ := by
  ext ⟨a, b⟩; simp [subPerm, permExp_apply]

/-- Choosing the first permutation matrix. -/
theorem decompCount_succ (r : ℕ) (M : Matrix (Fin k) (Fin k) ℕ) :
    decompCount (r + 1) M = ∑ σ : Perm (Fin k), if permExp σ ≤ expOf M then decompCount r (subPerm M σ) else 0 := by
  classical
  unfold decompCount
  rw [card_filter, ← Fintype.sum_equiv (Fin.consEquiv fun _ => Perm (Fin k)) _ _ (fun p => rfl),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  split_ifs with hle
  · rw [card_filter]
    refine sum_congr rfl fun τ _ => ?_
    rw [expOf_subPerm]
    congr 1
    exact propext ⟨fun h => by rw [← h, add_tsub_cancel_left], fun h => by rw [h, add_tsub_cancel_of_le hle]⟩
  · refine sum_eq_zero fun τ _ => ?_
    rw [ite_eq_right]
    intro h; exact hle (h ▸ le_self_add)

/-- For a `(0,1)`-matrix, the permanent counts the permutations `σ` with `P_σ ≤ M`. -/
theorem permanent_eq_card (M : Matrix (Fin k) (Fin k) ℕ) (hM : ∀ i j, M i j ≤ 1) :
    M.permanent = ∑ σ : Perm (Fin k), if permExp σ ≤ expOf M then 1 else 0 := by
  classical
  rw [Matrix.permanent]
  refine sum_congr rfl fun σ _ => ?_
  have hiff : permExp σ ≤ expOf M ↔ ∀ i, M (σ i) i = 1 := by
    constructor
    · intro h i
      have := h (σ i, i)
      simp only [permExp_apply, ite_true, expOf_apply] at this
      have := hM (σ i) i
      omega
    · intro h ⟨a, b⟩
      simp only [permExp_apply, expOf_apply]
      split_ifs with hb
      · rw [← hb, h b]
      · exact Nat.zero_le _
  by_cases h : ∀ i, M (σ i) i = 1
  · rw [ite_eq_left (hiff.2 h)]; exact prod_eq_one fun i _ => h i
  · rw [ite_eq_right (fun h' => h (hiff.1 h'))]
    simp only [not_forall] at h
    obtain ⟨i, hi⟩ := h
    have : M (σ i) i = 0 := by have := hM (σ i) i; omega
    exact prod_eq_zero (mem_univ i) this

/-- The bound `∏_{t=1}^r (t!)^(k/t)` of Lemma 2.6. -/
noncomputable def bregmanBound (k r : ℕ) : ℝ := ∏ t ∈ Icc 1 r, (t ! : ℝ) ^ ((k : ℝ) / t)

lemma bregmanBound_succ (k r : ℕ) :
    bregmanBound k (r + 1) = bregmanBound k r * ((r + 1)! : ℝ) ^ ((k : ℝ) / (r + 1 : ℕ)) := by
  rw [bregmanBound, prod_Icc_succ_top (by omega), bregmanBound]

lemma bregmanBound_nonneg (k r : ℕ) : 0 ≤ bregmanBound k r :=
  prod_nonneg fun t _ => Real.rpow_nonneg (by positivity) _

/-- The number of decompositions of a `(0,1)`-matrix with row sums `r` into `r` permutation matrices is at most
`∏_{t=1}^r (t!)^(k/t)`, given Brègman's theorem in the form `hB`. -/
theorem decompCount_le (hB : BregmanTheorem) : ∀ (r : ℕ) (M : Matrix (Fin k) (Fin k) ℕ), (∀ i j, M i j ≤ 1) →
    (∀ i, ∑ j, M i j = r) → (decompCount r M : ℝ) ≤ bregmanBound k r
  | 0, M, _, _ => by
    rw [bregmanBound, Icc_eq_empty (by omega), prod_empty]
    have : decompCount 0 M ≤ 1 := by
      unfold decompCount
      exact (card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  | r + 1, M, h01, hrow => by
    classical
    have ih := decompCount_le hB r
    -- every `M - P_σ` with `P_σ ≤ M` is a `(0,1)`-matrix with row sums `r`
    have hsub : ∀ σ : Perm (Fin k), permExp σ ≤ expOf M →
        (decompCount r (subPerm M σ) : ℝ) ≤ bregmanBound k r := fun σ hσ => by
      refine ih _ (fun i j => (Nat.sub_le _ _).trans (h01 i j)) fun a => ?_
      have hle : ∀ b ∈ (univ : Finset (Fin k)), (if σ b = a then 1 else 0) ≤ M a b := fun b _ => by
        have := hσ (a, b); simpa [permExp_apply] using this
      simp only [subPerm, Matrix.of_apply]
      rw [sum_tsub_distrib _ hle, hrow a]
      have : ∑ b, (if σ b = a then 1 else 0 : ℕ) = 1 := by
        rw [sum_eq_single (σ.symm a)]
        · simp
        · intro b _ hb; rw [ite_eq_right]; intro h; exact hb (by rw [← h]; simp)
        · simp
      rw [this]; rfl
    have hper := hB k M h01
    simp only [hrow, Nat.cast_add, Nat.cast_one] at hper
    rw [prod_const, card_univ, Fintype.card_fin, ← Real.rpow_mul_natCast (by positivity)] at hper
    rw [permanent_eq_card M h01] at hper
    rw [decompCount_succ, bregmanBound_succ]
    push_cast
    calc ∑ σ : Perm (Fin k), (if permExp σ ≤ expOf M then (decompCount r (subPerm M σ) : ℝ) else 0)
        ≤ ∑ σ : Perm (Fin k), (if permExp σ ≤ expOf M then bregmanBound k r else 0) :=
          sum_le_sum fun σ _ => by split_ifs with h; exact hsub σ h; exact le_rfl
      _ = bregmanBound k r * ((∑ σ : Perm (Fin k), if permExp σ ≤ expOf M then 1 else 0 : ℕ) : ℝ) := by
          rw [mul_comm]; push_cast; rw [sum_mul]; refine sum_congr rfl fun σ _ => ?_; split_ifs <;> simp
      _ ≤ bregmanBound k r * ((r + 1)! : ℝ) ^ ((k : ℝ) / ((r : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (bregmanBound_nonneg k r)
          refine hper.trans (le_of_eq ?_)
          congr 1
          ring

/-- **Lemma 2.6.** For a `k × k` matrix `M` with entries in `{0, 1}` and all row sums `r`,
`|c_r(M)| ≤ ∏_{t=1}^r (t!)^(k/t)`. -/
theorem abs_detCoeff_le_bregman {r : ℕ} (M : Matrix (Fin k) (Fin k) ℕ)
    (h01 : ∀ i j, M i j ≤ 1) (hrow : ∀ i, ∑ j, M i j = r) : (|detCoeff r M| : ℝ) ≤ bregmanBound k r := by
  have h1 := abs_detCoeff_le_decompCount r M
  have h2 := decompCount_le bregmanTheorem r M h01 hrow
  have h1' : (|detCoeff r M| : ℝ) ≤ (decompCount r M : ℝ) := by exact_mod_cast h1
  exact h1'.trans h2

/-- **Lemma 2.6** for `AT(n)`: `|AT(n)| ≤ ∏_{t=1}^{n-1} (t!)^(n/t) / (n-1)!`. -/
theorem abs_AT_le_bregman (n : ℕ) [NeZero n] :
    (|alonTarsiConstant n| : ℝ) ≤ bregmanBound n (n - 1) / (n - 1)! := by
  have h := abs_detCoeff_le_bregman (r := n - 1) (JsubI n) (fun i j => by simp only [JsubI, Matrix.of_apply]; split_ifs <;> omega)
    (fun i => by
      simp only [JsubI, Matrix.of_apply, sum_ite, sum_const_zero, sum_const, smul_eq_mul, mul_one, zero_add]
      rw [filter_not, card_sdiff_of_subset (filter_subset _ _)]
      simp [filter_eq])
  rw [detCoeff_JsubI] at h
  push_cast at h
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (n - 1)!)] at h
  have hf : (0 : ℝ) < (n - 1)! := by positivity
  rw [le_div_iff₀ hf]
  linarith

/-- **Lemma 2.6** for even `n`, in the form of the paper: `|AT(n)| ≤ ∏_{t=1}^{n} (t!)^(n/t) / (n! (n-1)!)`. -/
theorem abs_AT_le_bregman_even (n : ℕ) [NeZero n] (hn : Even n) :
    (|alonTarsiConstant n| : ℝ) ≤ bregmanBound n n / (n ! * (n - 1)!) := by
  have h := abs_detCoeff_le_bregman (r := n) (allOnes n) (fun i j => by simp [allOnes])
    (fun i => by simp [allOnes])
  rw [detCoeff_J n hn] at h
  push_cast at h
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity : (0 : ℝ) < n !), abs_of_pos (by positivity : (0 : ℝ) < (n - 1)!)] at h
  have hf : (0 : ℝ) < n ! * (n - 1)! := by positivity
  rw [le_div_iff₀ hf]
  linarith

/-- Upper bounds `a_t / 2^12 ≥ (t!)^(1/t)` for `1 ≤ t ≤ 16`. -/
def approxRoot (t : ℕ) : ℕ :=
  [4097, 5794, 7444, 9067, 10672, 12264, 13846, 15420, 16988, 18551, 20110, 21665, 23216, 24765, 26312,
    27856].getD (t - 1) 0

lemma approxRoot_spec : ∀ t ∈ Icc 1 16, t ! * 2 ^ (12 * t) ≤ approxRoot t ^ t := by decide

/-- Replacing `(t!)^(1/t)` by rational upper bounds `a_t / 2^D`. -/
theorem bregmanBound_le (k r D : ℕ) (a : ℕ → ℕ) (ha : ∀ t ∈ Icc 1 r, t ! * 2 ^ (D * t) ≤ a t ^ t) :
    bregmanBound k r ≤ (∏ t ∈ Icc 1 r, (a t : ℝ) ^ k) / 2 ^ (D * k * r) := by
  have h2 : (2 : ℝ) ^ (D * k * r) = ∏ _t ∈ Icc 1 r, ((2 : ℝ) ^ D) ^ k := by
    rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul, ← pow_mul, mul_assoc]
  rw [h2, ← prod_div_distrib, bregmanBound]
  refine prod_le_prod₀ (fun t _ => ?_) (fun t ht => ?_)
  · exact Real.rpow_nonneg (by positivity) _
  have ht1 : 1 ≤ t := (mem_Icc.1 ht).1
  set y : ℝ := a t / 2 ^ D with hy
  have hy0 : 0 ≤ y := by positivity
  have hxy : (t ! : ℝ) ≤ y ^ t := by
    rw [hy, div_pow, le_div_iff₀ (by positivity), ← pow_mul, mul_comm D t]
    exact_mod_cast (show t ! * 2 ^ (t * D) ≤ a t ^ t by rw [mul_comm t D]; exact ha t ht)
  have hroot : (t ! : ℝ) ^ ((t : ℝ)⁻¹) ≤ y := by
    calc (t ! : ℝ) ^ ((t : ℝ)⁻¹) ≤ (y ^ t) ^ ((t : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hxy (by positivity)
      _ = y := Real.pow_rpow_inv_natCast hy0 (by omega)
  rw [show (k : ℝ) / t = (t : ℝ)⁻¹ * k by ring, Real.rpow_mul_natCast (by positivity), ← div_pow]
  exact pow_le_pow_left₀ (by positivity) hroot k

/-- From a numerical check in `ℕ` to `|AT(n)| ≤ 2^B`. -/
theorem abs_AT_le_pow_two (n : ℕ) [NeZero n] (B : ℕ) (hn : n ≤ 17)
    (hnum : ∏ t ∈ Icc 1 (n - 1), approxRoot t ^ n ≤ 2 ^ (B + 12 * n * (n - 1)) * (n - 1)!) :
    |alonTarsiConstant n| ≤ 2 ^ B := by
  have h1 := abs_AT_le_bregman n
  have h2 := bregmanBound_le n (n - 1) 12 approxRoot fun t ht =>
    approxRoot_spec t (mem_Icc.2 ⟨(mem_Icc.1 ht).1, by have := (mem_Icc.1 ht).2; omega⟩)
  have h3 : (∏ t ∈ Icc 1 (n - 1), (approxRoot t : ℝ) ^ n) ≤ 2 ^ (B + 12 * n * (n - 1)) * (n - 1)! := by
    exact_mod_cast hnum
  have hf : (0 : ℝ) < (n - 1)! := by positivity
  have h4 : (|alonTarsiConstant n| : ℝ) ≤ 2 ^ B := by
    refine h1.trans ((div_le_div_of_nonneg_right h2 hf.le).trans ?_)
    rw [div_div, div_le_iff₀ (by positivity)]
    calc (∏ t ∈ Icc 1 (n - 1), (approxRoot t : ℝ) ^ n) ≤ 2 ^ (B + 12 * n * (n - 1)) * (n - 1)! := h3
      _ = 2 ^ B * (2 ^ (12 * n * (n - 1)) * (n - 1)!) := by rw [pow_add]; ring
  exact_mod_cast h4

/-- `|AT(11)| ≤ 2^126` (Lemma 2.6). -/
theorem abs_AT11_le : |alonTarsiConstant 11| ≤ 2 ^ 126 :=
  abs_AT_le_pow_two 11 126 (by norm_num) (by decide +kernel)

/-- `|AT(12)| ≤ 2^163` (Lemma 2.6). -/
theorem abs_AT12_le : |alonTarsiConstant 12| ≤ 2 ^ 163 :=
  abs_AT_le_pow_two 12 163 (by norm_num) (by decide +kernel)

/-- `|AT(13)| ≤ 2^207` (Lemma 2.6). -/
theorem abs_AT13_le : |alonTarsiConstant 13| ≤ 2 ^ 207 :=
  abs_AT_le_pow_two 13 207 (by norm_num) (by decide +kernel)

/-- `|AT(14)| ≤ 2^256` (Lemma 2.6). -/
theorem abs_AT14_le : |alonTarsiConstant 14| ≤ 2 ^ 256 :=
  abs_AT_le_pow_two 14 256 (by norm_num) (by decide +kernel)

/-- `|AT(15)| ≤ 2^312` (Lemma 2.6). -/
theorem abs_AT15_le : |alonTarsiConstant 15| ≤ 2 ^ 312 :=
  abs_AT_le_pow_two 15 312 (by norm_num) (by decide +kernel)

/-! ## The values of `AT(11)` to `AT(16)`, given the residues -/

/-- **Theorem 1.1, `n = 11`**, given the residues of the computation. -/
theorem alonTarsiConstant_11_eq (hres : HasResidues primary11 (alonTarsiConstant 11)) :
    alonTarsiConstant 11 = 9904985329671708711321600 :=
  alonTarsiConstant_11 hres (abs_AT11_le)

/-- **Theorem 1.1, `n = 12`**, given the residues of the computation. -/
theorem alonTarsiConstant_12_eq (hres : HasResidues primary12 (alonTarsiConstant 12)) :
    alonTarsiConstant 12 = 10643344143791234193695528976384000 :=
  alonTarsiConstant_12 hres (abs_AT12_le)

/-- **Theorem 1.1, `n = 13`**, given the residues of the computation. -/
theorem alonTarsiConstant_13_eq (hres : HasResidues primary13 (alonTarsiConstant 13)) :
    alonTarsiConstant 13 = -73133376277649894424387922335746752512000 :=
  alonTarsiConstant_13 hres (abs_AT13_le)

/-- **Theorem 1.1, `n = 14`**, given the residues of the computation. -/
theorem alonTarsiConstant_14_eq (hres : HasResidues primary14 (alonTarsiConstant 14)) :
    alonTarsiConstant 14 = 24040533935192477180932610082418587721375363891200000 :=
  alonTarsiConstant_14 hres (abs_AT14_le)

/-- **Theorem 1.1, `n = 15`**, given the residues of the computation. -/
theorem alonTarsiConstant_15_eq (hres : HasResidues primary15 (alonTarsiConstant 15)) :
    alonTarsiConstant 15 = -3995849544144290115745505286477796810240248915853049856000000 :=
  alonTarsiConstant_15 hres (abs_AT15_le)

/-- **Theorem 1.1, `n = 16`**, given the residues, the theorem of Stones and Wanless and Lemma 2.7. -/
theorem alonTarsiConstant_16_of_halfSize (hres : HasResidues primary16 (alonTarsiConstant 16))
    (hSW : StonesWanless16) (hHalf : HalfSizeBound 8) :
    alonTarsiConstant 16 =
      10226392768122068896613190789663904510054769039698648521737239787470848000000 :=
  alonTarsiConstant_16 hres hSW hHalf

/-- **Theorem 1.1, `n = 16`, as in the paper**: given the residues, the theorem of Stones and Wanless and Lemma 2.7
(general form, as a hypothesis; see `alonTarsiConstant_16_paper` for the version without it). -/
theorem alonTarsiConstant_16_of_lemma (hres : HasResidues primary16 (alonTarsiConstant 16))
    (hSW : StonesWanless16) (hL : HalfSizeLemma) :
    alonTarsiConstant 16 =
      10226392768122068896613190789663904510054769039698648521737239787470848000000 :=
  alonTarsiConstant_16 hres hSW (halfSizeBound8_of_lemma hL)

end AlonTarsiConstants
