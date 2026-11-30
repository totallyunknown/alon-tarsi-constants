/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib
import Common.LatinSquare

/-!
# Permanent formula for the number of Latin squares (Lemma 2.1)

`L_n = (-1)^(n^2) Σ_A (-1)^|A| per(A)^n`, summed over all `n × n` matrices `A` over `F_2` (read as 0/1 integer
matrices, `liftZ`), `|A|` the number of ones (`weight`). The `(1,-1)` form is [McKay and Wanless, Ann. Comb. 9
(2005), Theorem 3].

Proof outline:
1. `lpf_perm_pow`: `per(A)^n` counts the `n`-tuples `f` of permutations whose graphs (cells `(f k j, j)`) lie in
   the ones of `A`.
2. Exchange the sums. For fixed `f`, `Σ_A (-1)^|A| [graph f ⊆ A]` factors over the cells (`lpf_term_eq`); a cell
   outside the union gives `1 - 1 = 0`, a cell inside gives `-1` (`lpf_cellFactor_sum`). Only covering tuples
   remain, with value `(-1)^(n^2)` (`Covers`, `lpf_inner`).
3. Covering tuples correspond bijectively to Latin squares, symbol `k` in the cells `(f k j, j)` (`latinEquiv`,
   `lpf_card_eq`).

`latinCount n` is the number of maps `Fin n → Fin n → Fin n` with injective rows and columns; the `Fintype`
instance comes from `open Classical`.
-/

namespace PermanentFormula

open Finset

variable {n : ℕ}

/-- The 0/1 integer lift of a matrix over `F_2`. -/
def liftZ (A : Matrix (Fin n) (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => ((A i j).val : ℤ)

/-- Number of ones of a matrix over `F_2`. -/
def weight (A : Matrix (Fin n) (Fin n) (ZMod 2)) : ℕ :=
  (Finset.univ.filter (fun ij : Fin n × Fin n => A ij.1 ij.2 = 1)).card

open Classical in
/-- The number of Latin squares of order `n`. -/
noncomputable def latinCount (n : ℕ) : ℕ :=
  Fintype.card {L : Fin n → Fin n → Fin n // LatinSquare.IsLatin L}

/-- A tuple of `n` permutations (column `j` to row `f k j`) covers all cells. -/
def Covers (f : Fin n → Equiv.Perm (Fin n)) : Prop := ∀ i j, ∃ k, f k j = i

instance (f : Fin n → Equiv.Perm (Fin n)) : Decidable (Covers f) := by
  unfold Covers; infer_instance

/-- The lift is the indicator function of the ones. -/
lemma lpf_liftZ_eq (A : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    liftZ A i j = if A i j = 1 then 1 else 0 := by
  unfold liftZ
  generalize A i j = x
  fin_cases x <;> rfl

/-- Sum over `F_2`. -/
lemma lpf_sum_zmod2 (φ : ZMod 2 → ℤ) : ∑ x, φ x = φ 0 + φ 1 := Fin.sum_univ_two φ

/-- A double product of indicators is the indicator of the conjunction. -/
lemma lpf_prod_prod_boole {α β : Type*} [Fintype α] [Fintype β] (p : α → β → Prop)
    [∀ a b, Decidable (p a b)] [Decidable (∀ a b, p a b)] :
    ∏ a, ∏ b, (if p a b then (1 : ℤ) else 0) = if ∀ a b, p a b then 1 else 0 := by
  classical
  simp only [Fintype.prod_boole]
  congr 1

/-- `per(A)^n` counts the `n`-tuples of permutations whose graphs lie in the ones of `A`. -/
lemma lpf_perm_pow (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (liftZ A).permanent ^ n = ∑ f : Fin n → Equiv.Perm (Fin n),
      if ∀ k j, A (f k j) j = 1 then (1 : ℤ) else 0 := by
  classical
  rw [Matrix.permanent, Fintype.sum_pow]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [lpf_liftZ_eq]
  exact lpf_prod_prod_boole (fun k j => A (f k j) j = 1)

/-- The sign `(-1)^|A|` as a product over the cells. -/
lemma lpf_sign (A : Fin n → Fin n → ZMod 2) :
    (-1 : ℤ) ^ weight A = ∏ i, ∏ j, (if A i j = 1 then (-1 : ℤ) else 1) := by
  show (-1 : ℤ) ^ (Finset.univ.filter (fun ij : Fin n × Fin n => A ij.1 ij.2 = 1)).card = _
  rw [← Finset.prod_const, Finset.prod_filter, ← Fintype.prod_prod_type']

/-- Cell factor of the factorization: `cov` says whether the cell is hit by some `f k`. -/
def cellFactor (cov : Prop) [Decidable cov] (x : ZMod 2) : ℤ :=
  if cov then (if x = 1 then -1 else 0) else (if x = 1 then -1 else 1)

/-- Sum of the cell factor: `-1` for covered cells, `0` for free cells. -/
lemma lpf_cellFactor_sum (cov : Prop) [Decidable cov] :
    ∑ x, cellFactor cov x = if cov then -1 else 0 := by
  rw [lpf_sum_zmod2]
  unfold cellFactor
  split_ifs <;> simp_all

/-- The term `(-1)^|A| [graph f ⊆ A]` factors over the cells. -/
lemma lpf_term_eq (f : Fin n → Equiv.Perm (Fin n)) (A : Fin n → Fin n → ZMod 2) :
    (-1 : ℤ) ^ weight A * (if ∀ k j, A (f k j) j = 1 then (1 : ℤ) else 0) =
      ∏ i, ∏ j, cellFactor (∃ k, f k j = i) (A i j) := by
  have h : (if ∀ k j, A (f k j) j = 1 then (1 : ℤ) else 0) =
      ∏ i, ∏ j, (if (∃ k, f k j = i) → A i j = 1 then (1 : ℤ) else 0) := by
    refine Eq.trans ?_ (lpf_prod_prod_boole (fun i j => (∃ k, f k j = i) → A i j = 1)).symm
    apply if_congr _ rfl rfl
    constructor
    · rintro h i j ⟨k, rfl⟩
      exact h k j
    · intro h k j
      exact h _ j ⟨k, rfl⟩
  rw [h, lpf_sign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold cellFactor
  split_ifs <;> simp_all

/-- The cell product is `(-1)^(n*n)` for a covering tuple and `0` otherwise. -/
lemma lpf_prod_cover (f : Fin n → Equiv.Perm (Fin n)) :
    ∏ i, ∏ j, (if ∃ k, f k j = i then (-1 : ℤ) else 0) =
      if Covers f then (-1 : ℤ) ^ (n * n) else 0 := by
  simp only [Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul]
  rfl

/-- The signed sum over all `A` containing the graphs of `f` is `(-1)^(n*n)` if `f` covers all cells and `0`
otherwise. -/
lemma lpf_inner (f : Fin n → Equiv.Perm (Fin n)) :
    ∑ A : Matrix (Fin n) (Fin n) (ZMod 2),
        (-1 : ℤ) ^ weight A * (if ∀ k j, A (f k j) j = 1 then (1 : ℤ) else 0) =
      if Covers f then (-1 : ℤ) ^ (n * n) else 0 := by
  calc _ = ∑ A : Fin n → Fin n → ZMod 2, ∏ i, ∏ j, cellFactor (∃ k, f k j = i) (A i j) :=
        Finset.sum_congr rfl fun A _ => lpf_term_eq f A
    _ = ∏ i, ∑ r : Fin n → ZMod 2, ∏ j, cellFactor (∃ k, f k j = i) (r j) :=
        (Fintype.prod_sum (fun i (r : Fin n → ZMod 2) =>
          ∏ j, cellFactor (∃ k, f k j = i) (r j))).symm
    _ = ∏ i, ∏ j, ∑ x, cellFactor (∃ k, f k j = i) x := by
        refine Finset.prod_congr rfl fun i _ => ?_
        exact (Fintype.prod_sum (fun j x => cellFactor (∃ k, f k j = i) x)).symm
    _ = ∏ i, ∏ j, (if ∃ k, f k j = i then (-1 : ℤ) else 0) := by
        simp only [lpf_cellFactor_sum]
    _ = _ := lpf_prod_cover f

section Bijection

open LatinSquare

/-- Column `j` of a Latin square as a bijection row ↦ symbol. -/
noncomputable def colEquiv {L : Fin n → Fin n → Fin n} (hL : IsLatin L) (j : Fin n) :
    Fin n ≃ Fin n :=
  Equiv.ofBijective (fun i => L i j) (hL.col_bij rfl j)

/-- The inverse of `colEquiv` gives the row of a symbol. -/
lemma lpf_colEquiv_symm_apply {L : Fin n → Fin n → Fin n} (hL : IsLatin L) (j k : Fin n) :
    L ((colEquiv hL j).symm k) j = k :=
  (colEquiv hL j).apply_symm_apply k

/-- The inverse of `colEquiv` at an entry gives its row. -/
lemma lpf_colEquiv_symm_L {L : Fin n → Fin n → Fin n} (hL : IsLatin L) (i j : Fin n) :
    (colEquiv hL j).symm (L i j) = i :=
  (colEquiv hL j).symm_apply_apply i

/-- The cells of symbol `k` of a Latin square as a permutation column ↦ row. -/
noncomputable def symbolPerm {L : Fin n → Fin n → Fin n} (hL : IsLatin L) (k : Fin n) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun j => (colEquiv hL j).symm k) (Finite.injective_iff_bijective.mp
    (by
      intro j j' h
      have h' : (colEquiv hL j).symm k = (colEquiv hL j').symm k := h
      apply hL.row_inj ((colEquiv hL j).symm k)
      show L _ j = L _ j'
      rw [lpf_colEquiv_symm_apply hL, h', lpf_colEquiv_symm_apply hL]))

/-- Evaluation of `symbolPerm`. -/
lemma lpf_symbolPerm_apply {L : Fin n → Fin n → Fin n} (hL : IsLatin L) (k j : Fin n) :
    symbolPerm hL k j = (colEquiv hL j).symm k := rfl

/-- The symbol classes of a Latin square cover all cells. -/
lemma lpf_symbolPerm_covers {L : Fin n → Fin n → Fin n} (hL : IsLatin L) :
    Covers (symbolPerm hL) := fun i j => ⟨L i j, by
  rw [lpf_symbolPerm_apply, lpf_colEquiv_symm_L]⟩

/-- Column `j` of a covering tuple as a bijection symbol ↦ row. -/
noncomputable def rowEquiv {f : Fin n → Equiv.Perm (Fin n)} (hf : Covers f) (j : Fin n) :
    Fin n ≃ Fin n :=
  Equiv.ofBijective (fun k => f k j) (Function.Surjective.bijective_of_finite fun i => hf i j)

/-- The inverse of `rowEquiv` gives the symbol of a row. -/
lemma lpf_rowEquiv_symm_apply {f : Fin n → Equiv.Perm (Fin n)} (hf : Covers f) (i j : Fin n) :
    f ((rowEquiv hf j).symm i) j = i :=
  (rowEquiv hf j).apply_symm_apply i

/-- The inverse of `rowEquiv` at `f k j` gives `k`. -/
lemma lpf_rowEquiv_symm_f {f : Fin n → Equiv.Perm (Fin n)} (hf : Covers f) (k j : Fin n) :
    (rowEquiv hf j).symm (f k j) = k :=
  (rowEquiv hf j).symm_apply_apply k

/-- The Latin square of a covering tuple: symbol `k` in cell `(f k j, j)`. -/
noncomputable def squareOf {f : Fin n → Equiv.Perm (Fin n)} (hf : Covers f) :
    Fin n → Fin n → Fin n :=
  fun i j => (rowEquiv hf j).symm i

/-- The square of a covering tuple is Latin. -/
lemma lpf_squareOf_latin {f : Fin n → Equiv.Perm (Fin n)} (hf : Covers f) :
    IsLatin (squareOf hf) where
  row_inj i j j' h := by
    have h1 := lpf_rowEquiv_symm_apply hf i j
    have h2 := lpf_rowEquiv_symm_apply hf i j'
    unfold squareOf at h
    rw [h] at h1
    exact (f _).injective (h1.trans h2.symm)
  col_inj j := (rowEquiv hf j).symm.injective

/-- Latin squares correspond to `n`-tuples of permutations covering all cells. -/
noncomputable def latinEquiv (n : ℕ) :
    {L : Fin n → Fin n → Fin n // IsLatin L} ≃
      {f : Fin n → Equiv.Perm (Fin n) // Covers f} where
  toFun L := ⟨symbolPerm L.2, lpf_symbolPerm_covers L.2⟩
  invFun f := ⟨squareOf f.2, lpf_squareOf_latin f.2⟩
  left_inv L := by
    apply Subtype.ext
    funext i j
    change (rowEquiv _ j).symm i = L.1 i j
    rw [Equiv.symm_apply_eq]
    change i = symbolPerm L.2 (L.1 i j) j
    rw [lpf_symbolPerm_apply, lpf_colEquiv_symm_L]
  right_inv f := by
    apply Subtype.ext
    funext k
    refine Equiv.ext fun j => ?_
    change (colEquiv (lpf_squareOf_latin f.2) j).symm k = f.1 k j
    rw [Equiv.symm_apply_eq]
    change k = squareOf f.2 (f.1 k j) j
    unfold squareOf
    rw [lpf_rowEquiv_symm_f]

/-- Latin squares correspond bijectively to the `n`-tuples of permutations whose graphs cover all cells. -/
lemma lpf_card_eq (n : ℕ) :
    latinCount n = Fintype.card {f : Fin n → Equiv.Perm (Fin n) // Covers f} := by
  classical
  unfold latinCount
  exact Fintype.card_congr (latinEquiv n)

end Bijection

/-- Permanent formula: the number of Latin squares of order `n` is `(-1)^(n^2) Σ_A (-1)^|A| per(A)^n`, summed
over all 0/1 matrices `A`. -/
theorem lpf_latinCount_eq (n : ℕ) :
    (latinCount n : ℤ) = (-1 : ℤ) ^ (n * n) *
      ∑ A : Matrix (Fin n) (Fin n) (ZMod 2), (-1 : ℤ) ^ weight A * (liftZ A).permanent ^ n := by
  have hsum : ∑ A : Matrix (Fin n) (Fin n) (ZMod 2), (-1 : ℤ) ^ weight A * (liftZ A).permanent ^ n
      = (-1 : ℤ) ^ (n * n) * (Fintype.card {f : Fin n → Equiv.Perm (Fin n) // Covers f} : ℤ) := by
    calc _ = ∑ A : Matrix (Fin n) (Fin n) (ZMod 2), ∑ f : Fin n → Equiv.Perm (Fin n),
          (-1 : ℤ) ^ weight A * (if ∀ k j, A (f k j) j = 1 then (1 : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [lpf_perm_pow, Finset.mul_sum]
      _ = ∑ f : Fin n → Equiv.Perm (Fin n), ∑ A : Matrix (Fin n) (Fin n) (ZMod 2),
          (-1 : ℤ) ^ weight A * (if ∀ k j, A (f k j) j = 1 then (1 : ℤ) else 0) :=
          Finset.sum_comm
      _ = ∑ f : Fin n → Equiv.Perm (Fin n), if Covers f then (-1 : ℤ) ^ (n * n) else 0 :=
          Finset.sum_congr rfl fun f _ => lpf_inner f
      _ = _ := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            Fintype.card_subtype, mul_comm]
  rw [hsum, lpf_card_eq, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_mul]

end PermanentFormula
