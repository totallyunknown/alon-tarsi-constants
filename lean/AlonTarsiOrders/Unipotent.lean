/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib
import Common.DeterminantFormula

/-!
# Normalising Latin squares: `D_n`, the diagonal count and `U_n` (Lemma 2.4 (2), (3))

Symbols, rows and columns are `Fin n`; the symbol `1` of the paper is `0 : Fin n`. For a Latin square `L` the
symbol sign is `∏_k sgn(σ_k)`, where `σ_k` (`DeterminantFormula.symbolRowPerm`) sends row `i` to the column of
symbol `k` in row `i` (`symbolSign`). The signed count `D_n = DeterminantFormula.signedLatinCount n` is the sum of
the symbol signs over all Latin squares. We define

* `diagSignedCount n`: the same sum over the Latin squares with `L i i = 0` for all `i`, i.e. with `σ_0 = id`
  (the signed count of ordered decompositions of `J - I` into `n - 1` permutation matrices);
* `unipotentSignedCount n`: the sum over the Latin squares with `L i i = 0` for all `i` and first row
  `(0, 1, ..., n - 1)`; this is `U_n` of the paper.

Main results:

* `signedLatinCount_eq_zero_of_odd`: `D_n = 0` for odd `n > 1` (Section 1). Swapping two columns is an involution
  on Latin squares that multiplies each `sgn(σ_k)` by `-1`, hence the symbol sign by `(-1)^n = -1`.
* `signedLatinCount_eq_factorial_mul_diag` (Lemma 2.4 (3)): for even `n`, `D_n = n! * diagSignedCount n`.
  Permuting the columns by `σ_0` gives a bijection between Latin squares and pairs (permutation `π`, square with
  `σ_0 = id`); it multiplies the symbol sign by `sgn(π)^n = 1`.
* `diagSignedCount_eq` (Lemma 2.4 (2)): `diagSignedCount n = (n - 1)! * U_n`. Relabelling the symbols by a
  permutation fixing `0` keeps the diagonal and the symbol sign; every square with zero diagonal is the
  relabelling of exactly one square with first row `(0, 1, ..., n - 1)`, by the permutation given by its first row.
* `signedLatinCount_eq_unipotent`: for even `n`, `D_n = n! * (n - 1)! * U_n`.
-/

namespace AlonTarsiOrders

open Finset LatinSquare DeterminantFormula Equiv Nat

variable {n : ℕ}

/-! ## The symbol sign -/

/-- The symbol sign of a Latin square: the product over all symbols `k` of the sign of the permutation
row ↦ column of `k`. -/
noncomputable def symbolSign {L : Fin n → Fin n → Fin n} (hL : IsLatin L) : ℤ :=
  ∏ k, ((Perm.sign (symbolRowPerm hL k) : ℤˣ) : ℤ)

open Classical in
/-- `D_n` is the sum of the symbol signs. -/
lemma signedLatinCount_eq_sum_symbolSign (n : ℕ) :
    signedLatinCount n = ∑ L : {L : Fin n → Fin n → Fin n // IsLatin L}, symbolSign L.2 := rfl

/-- An even power of a sign is one: `sgn(τ)^m = 1` for even `m`. -/
lemma sign_pow_of_even (τ : Perm (Fin n)) {m : ℕ} (hm : Even m) :
    ((Perm.sign τ : ℤˣ) : ℤ) ^ m = 1 := by
  rcases Int.units_eq_one_or (Perm.sign τ) with h | h <;> simp [h, hm.neg_one_pow]

/-- A sum over pairs of a function of the second component. -/
lemma sum_prod_snd {α β : Type*} [Fintype α] [Fintype β] (f : β → ℤ) :
    ∑ p : α × β, f p.2 = Fintype.card α * ∑ b, f b := by
  rw [Fintype.sum_prod_type]
  simp

/-! ## Permuting the columns -/

/-- Permuting the columns of a square: column `j` of the new square is column `τ j` of `L`. -/
def permCols (L : Fin n → Fin n → Fin n) (τ : Perm (Fin n)) : Fin n → Fin n → Fin n :=
  fun i j => L i (τ j)

/-- Permuting the columns of a Latin square gives a Latin square. -/
lemma isLatin_permCols {L : Fin n → Fin n → Fin n} (hL : IsLatin L) (τ : Perm (Fin n)) :
    IsLatin (permCols L τ) where
  row_inj i := (hL.row_inj i).comp τ.injective
  col_inj j := hL.col_inj (τ j)

/-- After permuting the columns by `τ`, the permutation row ↦ column of symbol `k` is `τ⁻¹ * σ_k`. -/
lemma symbolRowPerm_permCols {L : Fin n → Fin n → Fin n} (hL : IsLatin L) (τ : Perm (Fin n)) (k : Fin n) :
    symbolRowPerm (isLatin_permCols hL τ) k = τ⁻¹ * symbolRowPerm hL k := by
  refine Equiv.ext fun i => ?_
  rw [ldf_symbolRowPerm_eq_iff]
  simp [permCols, ldf_symbolRowPerm_spec]

/-- Permuting the columns by `τ` multiplies the symbol sign by `sgn(τ)^n`. -/
lemma symbolSign_permCols {L : Fin n → Fin n → Fin n} (hL : IsLatin L) (τ : Perm (Fin n)) :
    symbolSign (isLatin_permCols hL τ) = ((Perm.sign τ : ℤˣ) : ℤ) ^ n * symbolSign hL := by
  unfold symbolSign
  simp only [symbolRowPerm_permCols hL τ, map_mul, Perm.sign_inv, Units.val_mul, prod_mul_distrib, prod_const,
    Finset.card_fin]

/-- Permuting the columns by `τ`, as a bijection of the Latin squares. -/
def permColsEquiv (n : ℕ) (τ : Perm (Fin n)) :
    {L : Fin n → Fin n → Fin n // IsLatin L} ≃ {L : Fin n → Fin n → Fin n // IsLatin L} where
  toFun L := ⟨permCols L.1 τ, isLatin_permCols L.2 τ⟩
  invFun L := ⟨permCols L.1 τ⁻¹, isLatin_permCols L.2 τ⁻¹⟩
  left_inv L := by
    apply Subtype.ext
    funext i j
    simp [permCols]
  right_inv L := by
    apply Subtype.ext
    funext i j
    simp [permCols]

/-- **Section 1.** For odd `n > 1` the signed count vanishes: `D_n = 0`. Swapping two columns is a bijection of the
Latin squares that changes the sign of every `σ_k`, hence multiplies the symbol sign by `(-1)^n = -1`. (For `n = 1`
the single Latin square gives `D_1 = 1`.) -/
theorem signedLatinCount_eq_zero_of_odd (hn : Odd n) (h1 : 1 < n) : signedLatinCount n = 0 := by
  classical
  have hab : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, h1⟩ := by simp [Fin.ext_iff]
  have h : signedLatinCount n = -signedLatinCount n := by
    rw [signedLatinCount_eq_sum_symbolSign, ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (permColsEquiv n (swap ⟨0, by omega⟩ ⟨1, h1⟩)) _ _ fun L => ?_
    show symbolSign L.2 = -symbolSign (isLatin_permCols L.2 (swap ⟨0, by omega⟩ ⟨1, h1⟩))
    rw [symbolSign_permCols L.2, Perm.sign_swap hab]
    simp [hn.neg_one_pow]
  linarith

/-! ## Normalising the symbol `0` to the diagonal (Lemma 2.4 (3)) -/

/-- `σ_0 = id` iff the symbol `0` fills the diagonal. -/
lemma symbolRowPerm_zero_eq_one_iff [NeZero n] {L : Fin n → Fin n → Fin n} (hL : IsLatin L) :
    symbolRowPerm hL 0 = 1 ↔ ∀ i, L i i = 0 := by
  rw [Perm.ext_iff]
  simp only [Perm.one_apply, ldf_symbolRowPerm_eq_iff]

open Classical in
/-- The signed count of the Latin squares with `L i i = 0` for all `i` (equivalently `σ_0 = id`): the sum of their
symbol signs. -/
noncomputable def diagSignedCount (n : ℕ) [NeZero n] : ℤ :=
  ∑ L : {L : Fin n → Fin n → Fin n // IsLatin L ∧ ∀ i, L i i = 0}, symbolSign L.2.1

/-- A Latin square corresponds to the pair `(σ_0, L')`, where `L'` is `L` with columns permuted by `σ_0`; the
square `L'` has the symbol `0` on the diagonal. -/
noncomputable def diagEquiv (n : ℕ) [NeZero n] :
    {L : Fin n → Fin n → Fin n // IsLatin L} ≃
      Perm (Fin n) × {L : Fin n → Fin n → Fin n // IsLatin L ∧ ∀ i, L i i = 0} where
  toFun L := (symbolRowPerm L.2 0, ⟨permCols L.1 (symbolRowPerm L.2 0), isLatin_permCols L.2 _,
    fun i => ldf_symbolRowPerm_spec L.2 0 i⟩)
  invFun p := ⟨permCols p.2.1 p.1⁻¹, isLatin_permCols p.2.2.1 _⟩
  left_inv L := by
    apply Subtype.ext
    funext i j
    simp [permCols]
  right_inv p := by
    obtain ⟨π, M, hM, hd⟩ := p
    have h1 : symbolRowPerm (isLatin_permCols hM π⁻¹) 0 = π := by
      rw [symbolRowPerm_permCols hM π⁻¹, (symbolRowPerm_zero_eq_one_iff hM).2 hd, inv_inv, mul_one]
    refine Prod.ext h1 (Subtype.ext ?_)
    show permCols (permCols M π⁻¹) (symbolRowPerm (isLatin_permCols hM π⁻¹) 0) = M
    rw [h1]
    funext i j
    simp [permCols]

/-- **Lemma 2.4 (3).** For even `n`, `D_n = n! * diagSignedCount n`. Permuting the columns of a Latin square by
its permutation `σ_0` moves the symbol `0` to the diagonal and multiplies the symbol sign by `sgn(σ_0)^n = 1`; each
of the `n!` permutations occurs as `σ_0` equally often. -/
theorem signedLatinCount_eq_factorial_mul_diag (n : ℕ) [NeZero n] (hn : Even n) :
    signedLatinCount n = n ! * diagSignedCount n := by
  classical
  have h := Fintype.sum_equiv (diagEquiv n) (fun L => symbolSign L.2)
    (fun p => (fun M : {L : Fin n → Fin n → Fin n // IsLatin L ∧ ∀ i, L i i = 0} => symbolSign M.2.1) p.2)
    (fun L => by
      show symbolSign L.2 = symbolSign (isLatin_permCols L.2 _)
      rw [symbolSign_permCols L.2, sign_pow_of_even _ hn, one_mul])
  rw [signedLatinCount_eq_sum_symbolSign, h]
  refine (sum_prod_snd (α := Perm (Fin n))
    (fun M : {L : Fin n → Fin n → Fin n // IsLatin L ∧ ∀ i, L i i = 0} => symbolSign M.2.1)).trans ?_
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

/-! ## Relabelling the symbols (Lemma 2.4 (2)) -/

/-- Relabelling the symbols of a square by `ρ`. -/
def relabel (ρ : Perm (Fin n)) (L : Fin n → Fin n → Fin n) : Fin n → Fin n → Fin n :=
  fun i j => ρ (L i j)

/-- Relabelling the symbols of a Latin square gives a Latin square. -/
lemma isLatin_relabel (ρ : Perm (Fin n)) {L : Fin n → Fin n → Fin n} (hL : IsLatin L) :
    IsLatin (relabel ρ L) where
  row_inj i := ρ.injective.comp (hL.row_inj i)
  col_inj j := ρ.injective.comp (hL.col_inj j)

/-- After relabelling by `ρ`, the symbol `k` sits where `ρ⁻¹ k` sat. -/
lemma symbolRowPerm_relabel (ρ : Perm (Fin n)) {L : Fin n → Fin n → Fin n} (hL : IsLatin L) (k : Fin n) :
    symbolRowPerm (isLatin_relabel ρ hL) k = symbolRowPerm hL (ρ⁻¹ k) := by
  refine Equiv.ext fun i => ?_
  rw [ldf_symbolRowPerm_eq_iff]
  simp [relabel, ldf_symbolRowPerm_spec]

/-- Relabelling the symbols permutes the factors of the symbol sign, so it keeps the symbol sign. -/
lemma symbolSign_relabel (ρ : Perm (Fin n)) {L : Fin n → Fin n → Fin n} (hL : IsLatin L) :
    symbolSign (isLatin_relabel ρ hL) = symbolSign hL := by
  unfold symbolSign
  simp only [symbolRowPerm_relabel ρ hL]
  exact Equiv.prod_comp ρ⁻¹ (fun k => ((Perm.sign (symbolRowPerm hL k) : ℤˣ) : ℤ))

/-- There are `(n - 1)!` permutations of `Fin n` fixing `0`. -/
lemma card_perm_fix_zero [NeZero n] : Fintype.card {ρ : Perm (Fin n) // ρ 0 = 0} = (n - 1)! := by
  classical
  have e : {ρ : Perm (Fin n) // ρ 0 = 0} ≃ Perm {a : Fin n // a ≠ 0} :=
    (Equiv.subtypeEquivRight (fun ρ => by simp)).trans
      (Perm.subtypeEquivSubtypePerm (fun a : Fin n => a ≠ 0)).symm
  rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_unique]

open Classical in
/-- `U_n`: the signed count of the unipotent Latin squares with first row in order, i.e. the sum of the symbol
signs of the Latin squares with `L i i = 0` for all `i` and `L 0 j = j` for all `j`. -/
noncomputable def unipotentSignedCount (n : ℕ) [NeZero n] : ℤ :=
  ∑ L : {L : Fin n → Fin n → Fin n // IsLatin L ∧ (∀ i, L i i = 0) ∧ ∀ j, L 0 j = j}, symbolSign L.2.1

/-- A Latin square with zero diagonal corresponds to the pair (its first row `ρ`, which fixes `0`; the square
relabelled by `ρ⁻¹`, which has first row `(0, 1, ..., n - 1)`). -/
noncomputable def unipotentEquiv (n : ℕ) [NeZero n] :
    {L : Fin n → Fin n → Fin n // IsLatin L ∧ ∀ i, L i i = 0} ≃
      {ρ : Perm (Fin n) // ρ 0 = 0} ×
        {L : Fin n → Fin n → Fin n // IsLatin L ∧ (∀ i, L i i = 0) ∧ ∀ j, L 0 j = j} where
  toFun M := (⟨rowPerm M.2.1 0, M.2.2 0⟩,
    ⟨relabel (rowPerm M.2.1 0)⁻¹ M.1, isLatin_relabel _ M.2.1,
      fun i => by
        show (rowPerm M.2.1 0)⁻¹ (M.1 i i) = 0
        rw [M.2.2 i, Perm.inv_eq_iff_eq]
        exact (M.2.2 0).symm,
      fun j => Perm.inv_eq_iff_eq.2 rfl⟩)
  invFun p := ⟨relabel p.1.1 p.2.1, isLatin_relabel _ p.2.2.1, fun i => by
    show p.1.1 (p.2.1 i i) = 0
    rw [p.2.2.2.1 i, p.1.2]⟩
  left_inv M := by
    apply Subtype.ext
    funext i j
    simp [relabel]
  right_inv p := by
    obtain ⟨⟨ρ, hρ⟩, U, hU, hd, hr⟩ := p
    have h1 : rowPerm (isLatin_relabel ρ hU) 0 = ρ :=
      Equiv.ext fun j => by
        show ρ (U 0 j) = ρ j
        rw [hr]
    refine Prod.ext (Subtype.ext h1) (Subtype.ext ?_)
    show relabel (rowPerm (isLatin_relabel ρ hU) 0)⁻¹ (relabel ρ U) = U
    rw [h1]
    funext i j
    simp [relabel]

/-- **Lemma 2.4 (2).** `diagSignedCount n = (n - 1)! * U_n`. The permutations of the symbols fixing `0` act freely
on the Latin squares with zero diagonal and keep the symbol sign; each orbit has `(n - 1)!` elements and contains
exactly one square with first row `(0, 1, ..., n - 1)`. -/
theorem diagSignedCount_eq (n : ℕ) [NeZero n] :
    diagSignedCount n = (n - 1)! * unipotentSignedCount n := by
  classical
  have h := Fintype.sum_equiv (unipotentEquiv n) (fun M => symbolSign M.2.1)
    (fun p => (fun L : {L : Fin n → Fin n → Fin n // IsLatin L ∧ (∀ i, L i i = 0) ∧ ∀ j, L 0 j = j} =>
      symbolSign L.2.1) p.2)
    (fun M => by
      show symbolSign M.2.1 = symbolSign (isLatin_relabel _ M.2.1)
      rw [symbolSign_relabel _ M.2.1])
  rw [diagSignedCount, h]
  refine (sum_prod_snd (α := {ρ : Perm (Fin n) // ρ 0 = 0})
    (fun L : {L : Fin n → Fin n → Fin n // IsLatin L ∧ (∀ i, L i i = 0) ∧ ∀ j, L 0 j = j} =>
      symbolSign L.2.1)).trans ?_
  rw [card_perm_fix_zero]
  rfl

/-- **Lemma 2.4 (2), (3).** For even `n ≥ 1`, `D_n = n! * (n - 1)! * U_n`. -/
theorem signedLatinCount_eq_unipotent (n : ℕ) [NeZero n] (hn : Even n) :
    signedLatinCount n = n ! * (n - 1)! * unipotentSignedCount n := by
  rw [signedLatinCount_eq_factorial_mul_diag n hn, diagSignedCount_eq, mul_assoc]

end AlonTarsiOrders
