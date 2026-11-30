/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiConstants.Constant

/-!
# Even and odd reduced Latin squares of odd order (Corollary 5.1)

A Latin square is reduced if its first row and its first column are in natural order. `R_n^e - R_n^o`
(`reducedEvenOdd n`) is the number of even minus the number of odd reduced Latin squares of order `n`.

* `alonTarsiEvenOdd_eq_AT` (Drisko's identity [(2) of Drisko 1998]): `L_n^e - L_n^o = n! (n-1)! AT(n)` for even `n`.
* The theorem of Aharoni and Loebl [Adv. Math. 282 (2015), Theorem 3.3] says that
  `L_(n-1)^e - L_(n-1)^o = (n-1)! (R_n^e - R_n^o)` for odd `n`. It is not proved here and enters as the hypothesis
  `AharoniLoebl n`.
* `reducedEvenOdd_eq` (**Corollary 5.1**): for odd `n = m + 2`, `R_n^e - R_n^o = (n-2)! AT(n-1)`, given
  `AharoniLoebl n`.
-/

namespace AlonTarsiConstants

open Finset Equiv LatinSquare DeterminantFormula AlonTarsiOrders
open scoped Nat

open Classical in
/-- `R_n^e - R_n^o`: the sum of the signs (product of the signs of the rows and the columns) of the reduced Latin
squares of order `n`. -/
noncomputable def reducedEvenOdd (n : ℕ) [NeZero n] : ℤ :=
  ∑ L : {L : Fin n → Fin n → Fin n // IsLatin L ∧ (∀ j, L 0 j = j) ∧ ∀ i, L i 0 = i},
    (∏ i, ((Perm.sign (rowPerm L.2.1 i) : ℤˣ) : ℤ)) * ∏ j, ((Perm.sign (colPerm L.2.1 j) : ℤˣ) : ℤ)

/-- **Drisko's identity.** For even `n`, `L_n^e - L_n^o = n! (n-1)! AT(n)`. -/
theorem alonTarsiEvenOdd_eq_AT (n : ℕ) [NeZero n] (hn : Even n) :
    alonTarsiEvenOdd n = n ! * (n - 1)! * alonTarsiConstant n := by
  rw [alonTarsiEvenOdd_eq, signedLatinCount_eq_unipotent n hn, unipotentSignedCount_eq, ← Nat.choose_two_right]
  have : ((-1 : ℤ) ^ n.choose 2) * (-1) ^ n.choose 2 = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  linear_combination (n ! * (n - 1)! * alonTarsiConstant n : ℤ) * this

/-- The theorem of Aharoni and Loebl [Adv. Math. 282 (2015), Theorem 3.3] for odd `n`:
`L_(n-1)^e - L_(n-1)^o = (n-1)! (R_n^e - R_n^o)`. Used as a hypothesis. -/
def AharoniLoebl (n : ℕ) [NeZero n] : Prop := alonTarsiEvenOdd (n - 1) = (n - 1)! * reducedEvenOdd n

/-- **Corollary 5.1.** For odd `n = m + 2`, given the theorem of Aharoni and Loebl,
`R_n^e - R_n^o = (n-2)! AT(n-1)`. -/
theorem reducedEvenOdd_eq (m : ℕ) (hn : Odd (m + 2)) (hAL : AharoniLoebl (m + 2)) :
    reducedEvenOdd (m + 2) = m ! * alonTarsiConstant (m + 1) := by
  have he : Even (m + 1) := by
    rcases hn with ⟨k, hk⟩; exact ⟨k, by omega⟩
  unfold AharoniLoebl at hAL
  rw [show m + 2 - 1 = m + 1 by omega, alonTarsiEvenOdd_eq_AT (m + 1) he, Nat.add_sub_cancel] at hAL
  have hpos : ((m + 1)! : ℤ) ≠ 0 := by positivity
  exact (mul_left_cancel₀ hpos (by rw [← hAL]; ring)).symm

/-- Corollary 5.1 for `n = 13, 15, 17`: `R_n^e - R_n^o = (n-2)! AT(n-1)`. -/
theorem reducedEvenOdd_13_15_17 (h13 : AharoniLoebl 13) (h15 : AharoniLoebl 15) (h17 : AharoniLoebl 17) :
    reducedEvenOdd 13 = 11 ! * alonTarsiConstant 12 ∧ reducedEvenOdd 15 = 13 ! * alonTarsiConstant 14 ∧
      reducedEvenOdd 17 = 15 ! * alonTarsiConstant 16 :=
  ⟨reducedEvenOdd_eq 11 (by decide) h13, reducedEvenOdd_eq 13 (by decide) h15,
    reducedEvenOdd_eq 15 (by decide) h17⟩

end AlonTarsiConstants
