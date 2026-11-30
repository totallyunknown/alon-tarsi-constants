/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# Brègman's theorem

For finite sets `ι`, `κ` and a relation `R ⊆ ι × κ`, let `S` be the set of bijections `f : ι ≃ κ` with `R i (f i)` for
all `i` and `r_i` the number of `k` with `R i k`. Brègman's theorem (Minc's conjecture) says

  `|S| ≤ ∏_i (r_i!)^(1/r_i)`,

i.e. the permanent of a `(0,1)`-matrix with row sums `r_i` is at most `∏_i (r_i!)^(1/r_i)`.

We follow Schrijver's proof [A. Schrijver, A short proof of Minc's conjecture, J. Combin. Theory Ser. A 25 (1978)],
in logarithmic form with `φ(r) = log(r!) / r`: `log |S| ≤ ∑_i φ(r_i)` (`log_card_perms_le`). Write `P = |S|`, `n = |ι|`
and `N_ik` for the number of `f ∈ S` with `f i = k`.

1. For each `i`, `∑_k N_ik = P` over the `r_i` values `k` with `R i k`, and convexity of `x log x` gives
   `P log P ≤ P log r_i + ∑_k N_ik log N_ik` (`row_jensen`).
2. `∑_k N_ik log N_ik = ∑_(f ∈ S) log N_(i, f i)` (`sum_fiber_log`).
3. `N_ik` is at most the number of bijections of the relation with row `i` and column `k` removed, whose row sums are
   `r_j - [R j k]`; by induction `log N_(i, f i) ≤ ∑_(j ≠ i) φ(r_j - [R j (f i)])` (`log_fiber_le`).
4. For `f ∈ S` and each `j`, exactly `r_j - 1` of the `i ≠ j` have `R j (f i)`, so
   `∑_(i ≠ j) φ(r_j - [R j (f i)]) = log((r_j - 1)!) + (n - r_j) φ(r_j)` (`sum_phi_column`).
5. Summing, `n P log P ≤ P ∑_j (log r_j + log((r_j - 1)!) + (n - r_j) φ(r_j)) = n P ∑_j φ(r_j)`.
-/

namespace AlonTarsiConstants.Bregman

open Finset Real
open scoped Nat

/-- `φ(r) = log(r!) / r` (and `φ(0) = 0`). -/
noncomputable def phi (r : ℕ) : ℝ := Real.log (r ! : ℝ) / r

lemma mul_phi (m : ℕ) : (m : ℝ) * phi m = Real.log (m ! : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [phi, mul_div_cancel₀ _ (by positivity)]

/-- `log r + log((r-1)!) = r φ(r)` for `r ≥ 1`. -/
lemma log_add_log_factorial (r : ℕ) (hr : 1 ≤ r) :
    Real.log r + Real.log ((r - 1)! : ℝ) = r * phi r := by
  rw [mul_phi, ← Real.log_mul (by positivity) (by positivity)]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast; ring

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The bijections `f : ι ≃ κ` with `R i (f i)` for all `i`. -/
def perms (R : ι → κ → Prop) [DecidableRel R] : Finset (ι ≃ κ) := univ.filter fun f => ∀ i, R i (f i)

/-- `r_i`: the number of `k` with `R i k`. -/
def rowCount (R : ι → κ → Prop) [DecidableRel R] (i : ι) : ℕ := (univ.filter (R i)).card

/-- `N_ik`: the number of `f ∈ S` with `f i = k`. -/
def fiber (R : ι → κ → Prop) [DecidableRel R] (i : ι) (k : κ) : ℕ := ((perms R).filter fun f => f i = k).card

variable (R : ι → κ → Prop) [DecidableRel R]

lemma mem_perms {f : ι ≃ κ} : f ∈ perms R ↔ ∀ i, R i (f i) := by simp [perms]

/-- `∑_k N_ik = P`. -/
lemma sum_fiber (i : ι) : ∑ k ∈ univ.filter (R i), (fiber R i k : ℝ) = (perms R).card := by
  have := card_eq_sum_card_fiberwise (f := fun f : ι ≃ κ => f i) (s := perms R) (t := univ.filter (R i))
    (fun f hf => by simpa using (mem_perms R).1 hf i)
  rw [this]; push_cast; rfl

/-- The rows have `r_i ≥ 1` when `S` is nonempty. -/
lemma one_le_rowCount (hP : 0 < (perms R).card) (i : ι) : 1 ≤ rowCount R i := by
  obtain ⟨f, hf⟩ := card_pos.1 hP
  exact card_pos.2 ⟨f i, by simpa using (mem_perms R).1 hf i⟩

/-- **Step 1.** `P log P ≤ P log r_i + ∑_k N_ik log N_ik`. -/
lemma row_jensen (hP : 0 < (perms R).card) (i : ι) :
    ((perms R).card : ℝ) * Real.log (perms R).card ≤ (perms R).card * Real.log (rowCount R i) +
      ∑ k ∈ univ.filter (R i), (fiber R i k : ℝ) * Real.log (fiber R i k) := by
  set P : ℝ := ((perms R).card : ℝ) with hPdef
  set r : ℝ := (rowCount R i : ℝ) with hrdef
  have hr : 0 < r := by have := one_le_rowCount R hP i; rw [hrdef]; exact_mod_cast this
  have hP' : 0 < P := by rw [hPdef]; exact_mod_cast hP
  have hJ := convexOn_mul_log.map_sum_le (t := univ.filter (R i)) (w := fun _ => 1 / r)
    (p := fun k => (fiber R i k : ℝ)) (fun _ _ => by positivity)
    (by rw [sum_const, nsmul_eq_mul, ← div_eq_mul_one_div]; exact div_self hr.ne')
    (fun k _ => Set.mem_Ici.2 (by positivity))
  simp only [smul_eq_mul, ← mul_sum, sum_fiber] at hJ
  rw [← hPdef, Real.log_mul (by positivity) hP'.ne', Real.log_div one_ne_zero hr.ne', Real.log_one,
    zero_sub] at hJ
  have h2 : 1 / r * P * (-Real.log r + Real.log P) * r ≤
      (1 / r * ∑ k ∈ univ.filter (R i), (fiber R i k : ℝ) * Real.log (fiber R i k)) * r :=
    mul_le_mul_of_nonneg_right hJ hr.le
  field_simp at h2
  linarith

/-- **Step 2.** `∑_k N_ik log N_ik = ∑_(f ∈ S) log N_(i, f i)`. -/
lemma sum_fiber_log (i : ι) : ∑ k ∈ univ.filter (R i), (fiber R i k : ℝ) * Real.log (fiber R i k) =
    ∑ f ∈ perms R, Real.log (fiber R i (f i)) := by
  rw [← sum_fiberwise_of_maps_to' (s := perms R) (g := fun f : ι ≃ κ => f i) (t := univ.filter (R i))
    (fun f hf => by simpa using (mem_perms R).1 hf i) (fun k => Real.log (fiber R i k))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_const, nsmul_eq_mul]
  rfl

/-! ### Removing row `i` and column `k` -/

/-- The relation with row `i` and column `k` removed. -/
def minorRel (i : ι) (k : κ) (j : {j // j ≠ i}) (l : {l // l ≠ k}) : Prop := R j.1 l.1

instance (i : ι) (k : κ) : DecidableRel (minorRel R i k) := fun j l => inferInstanceAs (Decidable (R j.1 l.1))

variable {R}

/-- Extending a bijection of the minor by `i ↦ k`. -/
def extend {i : ι} {k : κ} (g : {j // j ≠ i} ≃ {l // l ≠ k}) : ι ≃ κ where
  toFun j := if h : j = i then k else (g ⟨j, h⟩).1
  invFun l := if h : l = k then i else (g.symm ⟨l, h⟩).1
  left_inv j := by
    by_cases h : j = i
    · simp [h]
    · have h2 : (g ⟨j, h⟩).1 ≠ k := (g ⟨j, h⟩).2
      simp [h, h2]
  right_inv l := by
    by_cases h : l = k
    · simp [h]
    · have h2 : (g.symm ⟨l, h⟩).1 ≠ i := (g.symm ⟨l, h⟩).2
      simp [h, h2]

/-- `N_ik` is at most the number of bijections of the minor. -/
lemma fiber_le_minor (i : ι) (k : κ) : fiber R i k ≤ (perms (minorRel R i k)).card := by
  refine card_le_card_of_surjOn extend fun f hf => ?_
  simp only [coe_filter, Set.mem_ofPred_eq, mem_perms] at hf
  obtain ⟨hR, hfi⟩ := hf
  have hiff : ∀ j, j ≠ i ↔ f j ≠ k := fun j => by
    rw [← hfi]; exact f.injective.ne_iff.symm
  refine ⟨f.subtypeEquiv hiff, ?_, ?_⟩
  · simp only [coe_filter, Set.mem_ofPred_eq, perms, mem_univ, true_and]
    exact fun j => hR j.1
  · ext j
    by_cases h : j = i
    · simp [extend, h, hfi]
    · simp [extend, h]

variable (R)

omit [Fintype ι] [DecidableEq ι] in
/-- The row sums of the minor: `r_j - [R j k]`. -/
lemma rowCount_minor (i : ι) (k : κ) (j : {j // j ≠ i}) :
    rowCount (minorRel R i k) j = rowCount R j.1 - if R j.1 k then 1 else 0 := by
  have h1 : rowCount (minorRel R i k) j = ((univ.filter (R j.1)).erase k).card := by
    rw [rowCount, ← card_map (Function.Embedding.subtype _)]
    congr 1
    ext l
    simp [minorRel, and_comm]
  rw [h1]
  split_ifs with h
  · rw [card_erase_of_mem (by simpa using h)]; rfl
  · rw [erase_eq_of_notMem (by simpa using h)]; rfl

lemma card_minor {n : ℕ} (i : ι) (h : Fintype.card ι = n + 1) : Fintype.card {j // j ≠ i} = n := by
  rw [Fintype.card_subtype, filter_ne', card_erase_of_mem (mem_univ i), card_univ, h, Nat.add_sub_cancel]

/-- `r_j ≤ |ι|` when `S` is nonempty. -/
lemma rowCount_le_card (hP : 0 < (perms R).card) (j : ι) : rowCount R j ≤ Fintype.card ι := by
  obtain ⟨f, _⟩ := card_pos.1 hP
  rw [Fintype.card_congr f]
  exact (card_filter_le _ _).trans (by rw [card_univ])

/-- **Step 4.** For `f ∈ S`, exactly `r_j - 1` of the `i ≠ j` have `R j (f i)`. -/
lemma sum_phi_column {f : ι ≃ κ} (hf : f ∈ perms R) (j : ι) :
    ∑ i ∈ univ.erase j, phi (rowCount R j - if R j (f i) then 1 else 0) =
      Real.log ((rowCount R j - 1)! : ℝ) + ((Fintype.card ι - rowCount R j : ℕ) : ℝ) * phi (rowCount R j) := by
  have hP : 0 < (perms R).card := card_pos.2 ⟨f, hf⟩
  have hr1 := one_le_rowCount R hP j
  have hrn := rowCount_le_card R hP j
  have hall : (univ.filter fun i => R j (f i)).card = rowCount R j := by
    rw [rowCount, ← card_map f.toEmbedding]
    congr 1
    ext l
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨i, hi, hil⟩ => hil ▸ hi, fun hl => ⟨f.symm l, by simpa using hl, by simp⟩⟩
  have hc1 : ((univ.erase j).filter fun i => R j (f i)).card = rowCount R j - 1 := by
    rw [filter_erase, card_erase_of_mem (by simpa using (mem_perms R).1 hf j), hall]
  have hc2 : ((univ.erase j).filter fun i => ¬R j (f i)).card = Fintype.card ι - rowCount R j := by
    have := card_filter_add_card_filter_not (s := univ.erase j) (fun i => R j (f i))
    rw [card_erase_of_mem (mem_univ j), card_univ, hc1] at this
    omega
  have hsplit : ∀ i, phi (rowCount R j - if R j (f i) then 1 else 0) =
      if R j (f i) then phi (rowCount R j - 1) else phi (rowCount R j) := fun i => by
    split_ifs <;> simp
  simp only [hsplit]
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hc1, hc2, mul_phi]

/-- Exchanging the order in a sum over pairs of distinct elements. -/
lemma sum_sum_erase_comm (G : ι → ι → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, G i j = ∑ j, ∑ i ∈ univ.erase j, G i j := by
  simp only [sum_erase_eq_sub (mem_univ _), sum_sub_distrib]
  rw [sum_comm]

/-- **Brègman's theorem**, logarithmic form: `log |S| ≤ ∑_i φ(r_i)`. -/
theorem log_card_perms_le : ∀ (n : ℕ) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (R : ι → κ → Prop) [DecidableRel R], Fintype.card ι = n → 0 < (perms R).card →
      Real.log (perms R).card ≤ ∑ i, phi (rowCount R i)
  | 0, ι, κ, _, _, _, _, R, _, hn, hP => by
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hn
    have h1 : (perms R).card ≤ 1 :=
      card_le_one.2 fun a _ b _ => Equiv.ext fun x => isEmptyElim x
    have h2 : (perms R).card = 1 := by omega
    simp [h2]
  | n + 1, ι, κ, _, _, _, _, R, _, hn, hP => by
    set P : ℝ := ((perms R).card : ℝ) with hPdef
    have hP' : 0 < P := by rw [hPdef]; exact_mod_cast hP
    -- Step 3
    have h3 : ∀ i, ∀ f ∈ perms R, Real.log (fiber R i (f i)) ≤
        ∑ j ∈ univ.erase i, phi (rowCount R j - if R j (f i) then 1 else 0) := by
      intro i f hf
      have hfib : 0 < fiber R i (f i) := card_pos.2 ⟨f, by simp [hf]⟩
      have hle := fiber_le_minor (R := R) i (f i)
      have ih := log_card_perms_le n (minorRel R i (f i)) (card_minor i hn) (lt_of_lt_of_le hfib hle)
      calc Real.log (fiber R i (f i)) ≤ Real.log (perms (minorRel R i (f i))).card :=
            Real.log_le_log (by exact_mod_cast hfib) (by exact_mod_cast hle)
        _ ≤ ∑ j, phi (rowCount (minorRel R i (f i)) j) := ih
        _ = ∑ j : {j // j ≠ i}, phi (rowCount R j.1 - if R j.1 (f i) then 1 else 0) := by
            simp only [rowCount_minor]
        _ = _ := (sum_subtype (univ.erase i) (fun j => by simp)
              (fun j => phi (rowCount R j - if R j (f i) then 1 else 0))).symm
    -- Steps 1 to 3 summed over the rows
    have hsum : ((n + 1 : ℕ) : ℝ) * (P * Real.log P) ≤ ∑ i, (P * Real.log (rowCount R i) +
        ∑ f ∈ perms R, ∑ j ∈ univ.erase i, phi (rowCount R j - if R j (f i) then 1 else 0)) := by
      rw [← hn, ← card_univ, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun i _ => (row_jensen R hP i).trans ?_
      rw [sum_fiber_log]
      exact add_le_add (le_of_eq rfl) (sum_le_sum fun f hf => h3 i f hf)
    -- Step 4
    have hcol : ∑ i, ∑ f ∈ perms R, ∑ j ∈ univ.erase i, phi (rowCount R j - if R j (f i) then 1 else 0) =
        P * ∑ j, (Real.log ((rowCount R j - 1)! : ℝ) +
          ((Fintype.card ι - rowCount R j : ℕ) : ℝ) * phi (rowCount R j)) := by
      rw [sum_comm]
      rw [hPdef, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun f hf => ?_
      rw [sum_sum_erase_comm (fun i j => phi (rowCount R j - if R j (f i) then 1 else 0))]
      exact sum_congr rfl fun j _ => sum_phi_column R hf j
    rw [sum_add_distrib, ← mul_sum, hcol, ← mul_add, ← sum_add_distrib] at hsum
    -- Step 5
    have hterm : ∀ j, Real.log (rowCount R j) + (Real.log ((rowCount R j - 1)! : ℝ) +
        ((Fintype.card ι - rowCount R j : ℕ) : ℝ) * phi (rowCount R j)) = ((n + 1 : ℕ) : ℝ) * phi (rowCount R j) := by
      intro j
      have hr1 := one_le_rowCount R hP j
      have hrn := rowCount_le_card R hP j
      rw [← add_assoc, log_add_log_factorial _ hr1, Nat.cast_sub hrn, hn]
      ring
    simp only [hterm, ← mul_sum] at hsum
    have hn' : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have : ((n + 1 : ℕ) : ℝ) * P * Real.log P ≤ ((n + 1 : ℕ) : ℝ) * P * ∑ i, phi (rowCount R i) := by
      linarith
    exact le_of_mul_le_mul_left this (by positivity)

end AlonTarsiConstants.Bregman
