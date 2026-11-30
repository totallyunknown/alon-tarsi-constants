/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib
import Common.LatinSquare
import Common.PermanentFormula
import Common.WeightedPermanent

/-!
# Determinant formula for the signed number of Latin squares

For a Latin square `L` of order `n` and a symbol `k`, let `σ_k` be the permutation sending row `i` to the column of
symbol `k` in row `i` (`symbolRowPerm`). The signed count is `D_n = ∑_L ∏_k sgn(σ_k)` (`signedLatinCount`), and

  `D_n = (-1)^(n^2) Σ_A (-1)^|A| det(A)^n`,

summed over all `n × n` matrices `A` over `F_2` read as 0/1 integer matrices (`ldf_signedLatinCount_eq`). This is
Stones' formula [Kotlar, arXiv:1204.5276, Theorem 1.5]; the proof is that of the permanent formula
(`PermanentFormula.lpf_latinCount_eq`) with the sign weights carried along:
1. `ldf_det_pow`: `det(A)^n` is the sum of `∏_k sgn(f k)` over the `n`-tuples `f` of permutations whose graphs
   (cells `(f k j, j)`) lie in the ones of `A`.
2. Exchange the sums; the inner sum over `A` is `PermanentFormula.lpf_inner`: only covering tuples remain.
3. Covering tuples are Latin squares (`PermanentFormula.latinEquiv`), and `f k` is the inverse of `σ_k`.

By conjugation, `D_n` equals `L_n^re - L_n^ro`, the number of row-even minus the number of row-odd Latin squares
(`ldf_signedLatinCount_eq_alonTarsi`); this is the difference in the Alon–Tarsi conjecture up to sign.
-/

namespace DeterminantFormula

open Finset PermanentFormula LatinSquare WeightedPermanent

variable {n : ℕ}

/-- The cells of symbol `k` of a Latin square as a permutation row ↦ column. -/
noncomputable def symbolRowPerm {L : Fin n → Fin n → Fin n} (hL : IsLatin L) (k : Fin n) :
    Equiv.Perm (Fin n) :=
  (symbolPerm hL k).symm

/-- `symbolRowPerm hL k i` is the column of symbol `k` in row `i`. -/
lemma ldf_symbolRowPerm_spec {L : Fin n → Fin n → Fin n} (hL : IsLatin L) (k i : Fin n) :
    L i (symbolRowPerm hL k i) = k := by
  have h : symbolPerm hL k (symbolRowPerm hL k i) = i := (symbolPerm hL k).apply_symm_apply i
  calc L i (symbolRowPerm hL k i) = L (symbolPerm hL k (symbolRowPerm hL k i)) (symbolRowPerm hL k i) := by
        rw [h]
    _ = k := lpf_colEquiv_symm_apply hL _ k

open Classical in
/-- The signed number of Latin squares of order `n`: the sum over all Latin squares of the product over the symbols
of the sign of the permutation row ↦ column of that symbol. -/
noncomputable def signedLatinCount (n : ℕ) : ℤ :=
  ∑ L : {L : Fin n → Fin n → Fin n // IsLatin L}, ∏ k, ((Equiv.Perm.sign (symbolRowPerm L.2 k) : ℤˣ) : ℤ)

/-- `det(A)^n` is the signed count of the `n`-tuples of permutations whose graphs lie in the ones of `A`. -/
lemma ldf_det_pow (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (liftZ A).det ^ n = ∑ f : Fin n → Equiv.Perm (Fin n),
      (∏ k, sgnW (f k)) * if ∀ k j, A (f k j) j = 1 then (1 : ℤ) else 0 := by
  classical
  rw [← wper_sign, wper, Fintype.sum_pow]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [prod_mul_distrib]
  simp only [lpf_liftZ_eq]
  rw [lpf_prod_prod_boole (fun k j => A (f k j) j = 1)]

/-- Determinant formula: the signed number of Latin squares of order `n` is `(-1)^(n^2) Σ_A (-1)^|A| det(A)^n`,
summed over all 0/1 matrices `A`. -/
theorem ldf_signedLatinCount_eq (n : ℕ) :
    signedLatinCount n = (-1 : ℤ) ^ (n * n) *
      ∑ A : Matrix (Fin n) (Fin n) (ZMod 2), (-1 : ℤ) ^ weight A * (liftZ A).det ^ n := by
  classical
  set P : (Fin n → Equiv.Perm (Fin n)) → ℤ := fun f => ∏ k, sgnW (f k) with hP
  have hsum : ∑ A : Matrix (Fin n) (Fin n) (ZMod 2), (-1 : ℤ) ^ weight A * (liftZ A).det ^ n
      = (-1 : ℤ) ^ (n * n) * ∑ f : {f : Fin n → Equiv.Perm (Fin n) // Covers f}, P f.1 := by
    calc _ = ∑ A : Matrix (Fin n) (Fin n) (ZMod 2), ∑ f : Fin n → Equiv.Perm (Fin n),
          P f * ((-1 : ℤ) ^ weight A * (if ∀ k j, A (f k j) j = 1 then (1 : ℤ) else 0)) := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [ldf_det_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          ring
      _ = ∑ f : Fin n → Equiv.Perm (Fin n), P f * ∑ A : Matrix (Fin n) (Fin n) (ZMod 2),
          (-1 : ℤ) ^ weight A * (if ∀ k j, A (f k j) j = 1 then (1 : ℤ) else 0) := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ = ∑ f : Fin n → Equiv.Perm (Fin n), P f * (if Covers f then (-1 : ℤ) ^ (n * n) else 0) :=
          Finset.sum_congr rfl fun f _ => by rw [lpf_inner f]
      _ = (-1 : ℤ) ^ (n * n) * ∑ f ∈ univ.filter Covers, P f := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun f _ => ?_
          split_ifs <;> ring
      _ = _ := by
          congr 1
          exact (Finset.sum_subtype _ (by simp) P)
  have hL : signedLatinCount n = ∑ f : {f : Fin n → Equiv.Perm (Fin n) // Covers f}, P f.1 := by
    unfold signedLatinCount
    refine Fintype.sum_equiv (latinEquiv n) _ _ fun L => ?_
    simp only [hP, sgnW, symbolRowPerm, Equiv.Perm.sign_symm]
    rfl
  rw [hL, hsum, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-! ## The signed count is the Alon–Tarsi difference `L_n^re - L_n^ro` (row-even minus row-odd Latin squares) -/

/-- Row `i` of a Latin square as a permutation column ↦ symbol. -/
noncomputable def rowPerm {L : Fin n → Fin n → Fin n} (hL : IsLatin L) (i : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (L i) (hL.row_bij rfl i)

open Classical in
/-- The Alon–Tarsi difference `L_n^re - L_n^ro`: the sum over all Latin squares of the product of the signs of the rows
(each row a permutation column ↦ symbol). -/
noncomputable def alonTarsiNumber (n : ℕ) : ℤ :=
  ∑ L : {L : Fin n → Fin n → Fin n // IsLatin L}, ∏ i, ((Equiv.Perm.sign (rowPerm L.2 i) : ℤˣ) : ℤ)

/-- `symbolRowPerm hL k i = j` iff `L i j = k`. -/
lemma ldf_symbolRowPerm_eq_iff {L : Fin n → Fin n → Fin n} (hL : IsLatin L) (k i j : Fin n) :
    symbolRowPerm hL k i = j ↔ L i j = k := by
  constructor
  · rintro rfl; exact ldf_symbolRowPerm_spec hL k i
  · intro h
    exact hL.row_inj i ((ldf_symbolRowPerm_spec hL k i).trans h.symm)

/-- The conjugate `(k, i) ↦ column of symbol `k` in row `i`` of a Latin square is Latin. -/
lemma ldf_conj_latin {L : Fin n → Fin n → Fin n} (hL : IsLatin L) :
    IsLatin (fun k i => symbolRowPerm hL k i) where
  row_inj k := (symbolRowPerm hL k).injective
  col_inj i k k' h := by
    have h1 := ldf_symbolRowPerm_spec hL k i
    have h2 := ldf_symbolRowPerm_spec hL k' i
    simp only at h
    rw [h] at h1
    exact h1.symm.trans h2

/-- The signed count equals the Alon–Tarsi number: `D_n = L_n^re - L_n^ro`. The conjugation
`L ↦ ((k, i) ↦ column of symbol k in row i)` is a bijection of Latin squares whose rows are the permutations
`σ_k` of `L`. -/
theorem ldf_signedLatinCount_eq_alonTarsi (n : ℕ) : signedLatinCount n = alonTarsiNumber n := by
  classical
  let conj : {L : Fin n → Fin n → Fin n // IsLatin L} → {L : Fin n → Fin n → Fin n // IsLatin L} :=
    fun L => ⟨fun k i => symbolRowPerm L.2 k i, ldf_conj_latin L.2⟩
  have hinj : Function.Injective conj := by
    intro L1 L2 h
    apply Subtype.ext
    funext i j
    have h1 : symbolRowPerm L1.2 (L1.1 i j) i = j := (ldf_symbolRowPerm_eq_iff L1.2 _ i j).2 rfl
    have h2 : symbolRowPerm L2.2 (L1.1 i j) i = j := by
      have : symbolRowPerm L1.2 (L1.1 i j) i = symbolRowPerm L2.2 (L1.1 i j) i :=
        congrFun (congrFun (congrArg Subtype.val h) (L1.1 i j)) i
      rw [← this, h1]
    exact ((ldf_symbolRowPerm_eq_iff L2.2 _ i j).1 h2).symm
  have hbij : Function.Bijective conj := (Fintype.bijective_iff_injective_and_card conj).2 ⟨hinj, rfl⟩
  unfold signedLatinCount alonTarsiNumber
  refine Fintype.sum_bijective conj hbij _ _ fun L => ?_
  refine prod_congr rfl fun k _ => ?_
  congr 3
  ext i
  rfl

end DeterminantFormula
