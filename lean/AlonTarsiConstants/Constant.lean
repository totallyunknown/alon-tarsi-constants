/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiConstants.DetCoeff
import AlonTarsiOrders.Janssen

/-!
# The Alon-Tarsi constant as a coefficient (Lemma 2.1)

The sign of a Latin square is the product of the signs of its rows and columns. A Latin square of order `n` is
unipotent if all diagonal entries are equal. Following Zappa and Drisko, the Alon-Tarsi constant is

  `AT(n) = (fdels(n) - fdols(n)) / (n - 1)!`,

where `fdels(n) - fdols(n)` (`fixedDiagEvenOdd n`) is the number of even minus the number of odd Latin squares of
order `n` with all diagonal entries equal to one fixed symbol (here `0 : Fin n`). The division is exact
(`fixedDiagEvenOdd_eq`), and `AT(n) = (-1)^C(n,2) U_n` (`alonTarsiConstant_eq`), where
`U_n = AlonTarsiOrders.unipotentSignedCount n` is the signed count by symbol permutations of the unipotent squares
with first row in order.

Main results (Lemma 2.1 of the paper):
* `detCoeff_JsubI`: `c_(n-1)(J_n - I_n) = (-1)^C(n,2) (n-1)! AT(n)` for `n ≥ 1`.
* `detCoeff_J`: `c_n(J_n) = (-1)^C(n,2) n! (n-1)! AT(n)` for even `n`.

Both follow from equation (2.1): an `n`-tuple of permutations whose permutation matrices sum to `J_n` is a Latin
square (`sum_permExp_eq_J_iff`, `PermanentFormula.latinEquiv`), and by Janssen's identity the sign of a Latin square is
`(-1)^C(n,2)` times the product of the signs of its symbol permutations (`AlonTarsiOrders.rowColSign_eq`). The
tuples for `J_n - I_n` are those for `J_n` with first permutation the identity, i.e. the Latin squares with symbol `0`
on the diagonal.
-/

namespace AlonTarsiConstants

open Finset Equiv LatinSquare PermanentFormula DeterminantFormula AlonTarsiOrders
open scoped Nat

variable {n : ℕ}

/-- The all-ones matrix `J_n`. -/
def allOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun _ _ => 1

/-- The matrix `J_n - I_n`. -/
def JsubI (n : ℕ) : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j => if i = j then 0 else 1

open Classical in
/-- `fdels(n) - fdols(n)`: the sum of the signs (product of the signs of the rows and the columns) of the Latin
squares of order `n` with all diagonal entries equal to `0`. -/
noncomputable def fixedDiagEvenOdd (n : ℕ) [NeZero n] : ℤ :=
  ∑ L : {L : Fin n → Fin n → Fin n // IsLatin L ∧ ∀ i, L i i = 0},
    (∏ i, ((Perm.sign (rowPerm L.2.1 i) : ℤˣ) : ℤ)) * ∏ j, ((Perm.sign (colPerm L.2.1 j) : ℤˣ) : ℤ)

/-- The Alon-Tarsi constant `AT(n) = (fdels(n) - fdols(n)) / (n - 1)!`. -/
noncomputable def alonTarsiConstant (n : ℕ) [NeZero n] : ℤ := fixedDiagEvenOdd n / ((n - 1)! : ℤ)

/-- `fdels(n) - fdols(n) = (-1)^C(n,2) (n-1)! U_n`. -/
theorem fixedDiagEvenOdd_eq (n : ℕ) [NeZero n] :
    fixedDiagEvenOdd n = (-1) ^ n.choose 2 * ((n - 1)! * unipotentSignedCount n) := by
  classical
  rw [← diagSignedCount_eq, Nat.choose_two_right, diagSignedCount, mul_sum]
  unfold fixedDiagEvenOdd
  exact sum_congr rfl fun L _ => rowColSign_eq L.2.1

/-- `AT(n) = (-1)^C(n,2) U_n`. -/
theorem alonTarsiConstant_eq (n : ℕ) [NeZero n] :
    alonTarsiConstant n = (-1) ^ n.choose 2 * unipotentSignedCount n := by
  rw [alonTarsiConstant, fixedDiagEvenOdd_eq, mul_left_comm]
  exact Int.mul_ediv_cancel_left _ (by positivity)

/-- `fdels(n) - fdols(n) = (n - 1)! AT(n)`: the division in the definition of `AT(n)` is exact. -/
theorem fixedDiagEvenOdd_eq_mul (n : ℕ) [NeZero n] :
    fixedDiagEvenOdd n = (n - 1)! * alonTarsiConstant n := by
  rw [fixedDiagEvenOdd_eq, alonTarsiConstant_eq]; ring

/-- `U_n = (-1)^C(n,2) AT(n)`. -/
lemma unipotentSignedCount_eq (n : ℕ) [NeZero n] :
    unipotentSignedCount n = (-1) ^ n.choose 2 * alonTarsiConstant n := by
  rw [alonTarsiConstant_eq, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp

/-! ## Tuples of permutations summing to `J_n` are Latin squares -/

lemma expOf_allOnes (w : Fin n × Fin n) : expOf (allOnes n) w = 1 := rfl

/-- The permutation matrices of an `n`-tuple sum to `J_n` iff the tuple covers every cell. -/
lemma sum_permExp_eq_J_iff (f : Fin n → Perm (Fin n)) :
    ∑ s, permExp (f s) = expOf (allOnes n) ↔ Covers f := by
  classical
  constructor
  · intro h i j
    have := DFunLike.congr_fun h (i, j)
    simp only [Finsupp.finsetSum_apply, permExp_apply, expOf_allOnes] at this
    obtain ⟨s, -, hs⟩ := exists_ne_zero_of_sum_ne_zero (this ▸ one_ne_zero)
    by_cases h' : f s j = i
    · exact ⟨s, h'⟩
    · exact absurd (ite_eq_right h') hs
  · intro hf
    ext ⟨i, j⟩
    simp only [Finsupp.finsetSum_apply, permExp_apply, expOf_allOnes]
    have hsurj : Function.Surjective fun s => f s j := fun i => hf i j
    have hinj := Finite.injective_iff_surjective.2 hsurj
    obtain ⟨s0, hs0⟩ := hf i j
    rw [sum_eq_single s0]
    · simp [hs0]
    · intro s _ hs; rw [ite_eq_right]; intro h; exact hs (hinj (h.trans hs0.symm))
    · simp

/-- The symbol sign through the permutations column ↦ row. -/
lemma symbolSign_eq_prod_symbolPerm {L : Fin n → Fin n → Fin n} (hL : IsLatin L) :
    symbolSign hL = ∏ k, sgn (symbolPerm hL k) := by
  simp only [symbolSign, symbolRowPerm, Perm.sign_symm]

open Classical in
/-- Summing over the tuples whose permutation matrices sum to `J_n`, restricted by a property `Q`, is summing over
the Latin squares with `Q` for their symbol permutations. -/
lemma sum_J_filter (Q : (Fin n → Perm (Fin n)) → Prop) [DecidablePred Q] :
    ∑ f : Fin n → Perm (Fin n), (if ∑ s, permExp (f s) = expOf (allOnes n) ∧ Q f then ∏ s, sgn (f s) else 0) =
      ∑ L : {L : Fin n → Fin n → Fin n // IsLatin L}, if Q (symbolPerm L.2) then symbolSign L.2 else 0 := by
  have h1 : ∀ f : Fin n → Perm (Fin n),
      (if ∑ s, permExp (f s) = expOf (allOnes n) ∧ Q f then ∏ s, sgn (f s) else 0) =
        if Covers f then (if Q f then ∏ s, sgn (f s) else 0) else 0 := fun f => by
    by_cases hc : Covers f <;> simp [sum_permExp_eq_J_iff, hc]
  simp only [h1]
  rw [← sum_filter, sum_subtype (univ.filter Covers) (p := Covers) (by simp)]
  refine (Fintype.sum_equiv (latinEquiv n).symm _ _ fun f => ?_)
  have : f = latinEquiv n ((latinEquiv n).symm f) := by simp
  conv_lhs => rw [this]
  simp only [latinEquiv, Equiv.coe_fn_mk, symbolSign_eq_prod_symbolPerm]
  rfl

/-- `c_n(J_n) = D_n`, the signed count of all Latin squares of order `n`. -/
theorem detCoeff_J_eq_signedLatinCount (n : ℕ) : detCoeff n (allOnes n) = signedLatinCount n := by
  classical
  rw [detCoeff_eq_sum]
  have := sum_J_filter (n := n) (fun _ => True)
  simp only [and_true, ite_true] at this
  rw [this, signedLatinCount_eq_sum_symbolSign]

/-- **Lemma 2.1 (2).** For even `n`, `c_n(J_n) = (-1)^C(n,2) n! (n-1)! AT(n)`. -/
theorem detCoeff_J (n : ℕ) [NeZero n] (hn : Even n) :
    detCoeff n (allOnes n) = (-1) ^ n.choose 2 * n ! * (n - 1)! * alonTarsiConstant n := by
  rw [detCoeff_J_eq_signedLatinCount, signedLatinCount_eq_unipotent n hn, unipotentSignedCount_eq]
  ring

/-- `J_n = I_n + (J_n - I_n)` on exponents. -/
lemma expOf_allOnes_eq (m : ℕ) : expOf (allOnes (m + 1)) = permExp 1 + expOf (JsubI (m + 1)) := by
  ext ⟨a, b⟩
  simp only [expOf_apply, allOnes, JsubI, Matrix.of_apply, Finsupp.add_apply, permExp_apply, Perm.one_apply]
  by_cases h : b = a
  · subst h; simp
  · simp [h, Ne.symm h]

/-- `σ_0 = id` (as a permutation column ↦ row) iff the symbol `0` fills the diagonal. -/
lemma symbolPerm_zero_eq_one_iff {m : ℕ} {L : Fin (m + 1) → Fin (m + 1) → Fin (m + 1)} (hL : IsLatin L) :
    symbolPerm hL 0 = 1 ↔ ∀ i, L i i = 0 := by
  rw [← symbolRowPerm_zero_eq_one_iff hL, symbolRowPerm]
  constructor
  · intro h; rw [h]; rfl
  · intro h
    have := congrArg Equiv.symm h
    rw [Equiv.symm_symm] at this
    rw [this]; rfl

open Classical in
/-- `c_m(J_(m+1) - I_(m+1))` is the signed count (by symbol permutations) of the Latin squares with symbol `0` on
the diagonal. -/
theorem detCoeff_JsubI_eq_diag (m : ℕ) : detCoeff m (JsubI (m + 1)) = diagSignedCount (m + 1) := by
  set G : (Fin (m + 1) → Perm (Fin (m + 1))) → ℤ := fun f =>
    if ∑ s, permExp (f s) = expOf (allOnes (m + 1)) ∧ f 0 = 1 then ∏ s, sgn (f s) else 0 with hG
  -- step 1: tuples for `J - I` are tuples for `J` starting with the identity
  have h1 : detCoeff m (JsubI (m + 1)) = ∑ f, G f := by
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Perm (Fin (m + 1))) (fun p => G (Fin.cons p.1 p.2)) G
      (fun p => rfl), Fintype.sum_prod_type, sum_eq_single (1 : Perm (Fin (m + 1)))]
    · rw [detCoeff_eq_sum]
      refine sum_congr rfl fun τ _ => ?_
      simp only [hG, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, expOf_allOnes_eq,
        add_right_inj, and_true, sgn, Perm.sign_one, Units.val_one, one_mul]
    · intro a _ ha
      refine sum_eq_zero fun τ _ => ?_
      simp [hG, ha]
    · simp
  -- step 2: these are the Latin squares with zero diagonal
  have h2 := sum_J_filter (n := m + 1) (fun f => f 0 = 1)
  refine h1.trans (h2.trans ?_)
  rw [diagSignedCount, ← sum_filter]
  rw [sum_subtype (univ.filter fun L : {L : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) // IsLatin L} =>
    symbolPerm L.2 0 = 1) (p := fun L => ∀ i, L.1 i i = 0)
    (fun L => by simp [symbolPerm_zero_eq_one_iff])]
  exact Fintype.sum_equiv (subtypeSubtypeEquivSubtypeInter (fun L : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) => IsLatin L)
    (fun L => ∀ i, L i i = 0)) (fun a => symbolSign a.1.2) (fun L => symbolSign L.2.1) fun L => rfl

/-- **Lemma 2.1 (1).** `c_(n-1)(J_n - I_n) = (-1)^C(n,2) (n-1)! AT(n)` for every `n ≥ 1`. -/
theorem detCoeff_JsubI (n : ℕ) [NeZero n] :
    detCoeff (n - 1) (JsubI n) = (-1) ^ n.choose 2 * (n - 1)! * alonTarsiConstant n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  rw [Nat.add_sub_cancel, detCoeff_JsubI_eq_diag, diagSignedCount_eq, unipotentSignedCount_eq,
    Nat.add_sub_cancel]
  ring

end AlonTarsiConstants
