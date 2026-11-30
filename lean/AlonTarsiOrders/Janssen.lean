/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Common.DeterminantFormula
import AlonTarsiOrders.Unipotent

/-!
# Janssen's sign identity for Latin squares

For a Latin square `L` of order `n` there are three families of `n` permutations: the rows (`rowPerm`, column ↦
symbol), the columns (`colPerm`, row ↦ symbol) and the symbols (`symbolRowPerm`, row ↦ column). Janssen's identity
[J. C. M. Janssen, On even and odd Latin squares, J. Combin. Theory Ser. A 69 (1995), Theorem 3.2; see also
I. M. Wanless, Cycle switches in Latin squares, Graphs Combin. 20 (2004), Proposition 2] states

  `(∏ rows sgn) · (∏ columns sgn) · (∏ symbols sgn) = (-1)^(n(n-1)/2)`

(`janssen_sign_identity`). It turns the signed count `D_n` into the difference `L_n^e - L_n^o` of the Alon–Tarsi
conjecture, where a Latin square is even if the product of the signs of its rows and columns is `1`:
`alonTarsiEvenOdd n = (-1)^(n(n-1)/2) D_n` (`alonTarsiEvenOdd_eq`).

This file is a copy of `AlonTarsiOrders/Janssen.lean` of github.com/totallyunknown/latin-squares-lean (tag
`alon-tarsi-26-v1`) without its corollaries for the orders 26, 94 and 118, which need the rest of that library.

## Proof

Consider the following permutations of the cells `Fin n × Fin n`, writing `s = L r c`:
* `α : (r, c) ↦ (r, s)`, which acts on the second coordinate by the row permutation of `r`, so
  `sgn α = ∏ rows sgn` (`Equiv.Perm.sign_prodCongrRight`);
* `β : (r, c) ↦ (s, c)`, which acts on the first coordinate by the column permutation of `c`, so
  `sgn β = ∏ columns sgn` (`Equiv.Perm.sign_prodCongrLeft`);
* `γ : (s, r) ↦ (s, c)`, which acts on the second coordinate by the symbol permutation of `s`, so
  `sgn γ = ∏ symbols sgn`;
* `τ : (a, b) ↦ (b, a)`, an involution with `n` fixed points, so `sgn τ = (-1)^((n^2 - n)/2)`.

Then `β = γ ∘ τ ∘ α` (`colPerms_eq`): `(r, c) ↦ (r, s) ↦ (s, r) ↦ (s, c)`. Taking signs gives
`∏ columns = ∏ symbols · sgn τ · ∏ rows`, and since all signs are `±1` this is the identity. For `n = 2` and the square
`[[0, 1], [1, 0]]` the three products are `-1, -1, -1` and `(-1)^1 = -1`.
-/

namespace AlonTarsiOrders

open Finset Equiv DeterminantFormula LatinSquare

variable {n : ℕ}

/-- Column `j` of a Latin square as a permutation row ↦ symbol. -/
noncomputable def colPerm {L : Fin n → Fin n → Fin n} (hL : IsLatin L) (j : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => L i j) (hL.col_bij rfl j)

/-- `colPerm hL j i = L i j`. -/
@[simp] lemma colPerm_apply {L : Fin n → Fin n → Fin n} (hL : IsLatin L) (j i : Fin n) :
    colPerm hL j i = L i j := rfl

/-- `rowPerm hL i j = L i j`. -/
@[simp] lemma rowPerm_apply {L : Fin n → Fin n → Fin n} (hL : IsLatin L) (i j : Fin n) :
    rowPerm hL i j = L i j := rfl

/-- The sign of the coordinate swap `(a, b) ↦ (b, a)` of `Fin n × Fin n` is `(-1)^(n(n-1)/2)`. -/
lemma sign_prodComm_fin (n : ℕ) :
    Perm.sign (Equiv.prodComm (Fin n) (Fin n)) = (-1) ^ (n * (n - 1) / 2) := by
  classical
  have h2 : (Equiv.prodComm (Fin n) (Fin n) : Perm (Fin n × Fin n)) ^ 2 = 1 := by
    ext x <;> simp [sq]
  rw [Perm.sign_of_pow_two_eq_one h2]
  have hfix : Fintype.card (Function.fixedPoints (Equiv.prodComm (Fin n) (Fin n) : Perm (Fin n × Fin n))) = n := by
    have h : Fintype.card (Fin n) =
        Fintype.card (Function.fixedPoints (Equiv.prodComm (Fin n) (Fin n) : Perm (Fin n × Fin n))) := by
      refine Fintype.card_of_bijective (f := fun a : Fin n => ⟨(a, a), ?_⟩) ⟨?_, ?_⟩
      · simp [Function.IsFixedPt]
      · intro a b h
        simpa using congrArg (fun x => x.1.1) h
      · rintro ⟨⟨a, b⟩, hx⟩
        have hab : b = a := by
          have := congrArg Prod.fst (show (Equiv.prodComm (Fin n) (Fin n)) (a, b) = (a, b) from hx)
          simpa using this
        subst hab
        exact ⟨b, rfl⟩
    rw [← h, Fintype.card_fin]
  rw [hfix, Fintype.card_prod, Fintype.card_fin]
  congr 1
  rw [Nat.mul_sub_one]

/-- The cell permutation `(r, c) ↦ (L r c, c)` (columns) factors as `(r, c) ↦ (r, L r c)` (rows), then the coordinate
swap, then `(s, r) ↦ (s, column of s in row r)` (symbols). -/
lemma colPerms_eq {L : Fin n → Fin n → Fin n} (hL : IsLatin L) :
    Equiv.prodCongrLeft (fun j => colPerm hL j) =
      Equiv.prodCongrRight (fun k => symbolRowPerm hL k) *
        ((Equiv.prodComm (Fin n) (Fin n) : Perm (Fin n × Fin n)) * Equiv.prodCongrRight (fun i => rowPerm hL i)) := by
  ext ⟨r, c⟩
  · simp [Perm.mul_apply]
  · simp only [Perm.mul_apply, prodCongrRight_apply, prodComm_apply, Prod.swap_prod_mk, prodCongrLeft_apply,
      rowPerm_apply]
    rw [(ldf_symbolRowPerm_eq_iff hL _ r c).2 rfl]

/-- **Janssen's identity** (unit form): the product of the signs of the rows, the columns and the symbol permutations
of a Latin square of order `n` is `(-1)^(n(n-1)/2)`. -/
theorem janssen_sign_identity_units {L : Fin n → Fin n → Fin n} (hL : IsLatin L) :
    (∏ i, Perm.sign (rowPerm hL i)) * (∏ j, Perm.sign (colPerm hL j)) * (∏ k, Perm.sign (symbolRowPerm hL k)) =
      (-1) ^ (n * (n - 1) / 2) := by
  have h := congrArg Perm.sign (colPerms_eq hL)
  rw [map_mul, map_mul, Perm.sign_prodCongrLeft, Perm.sign_prodCongrRight, Perm.sign_prodCongrRight,
    sign_prodComm_fin] at h
  rw [h]
  set R := ∏ i, Perm.sign (rowPerm hL i)
  set S := ∏ k, Perm.sign (symbolRowPerm hL k)
  set T : ℤˣ := (-1) ^ (n * (n - 1) / 2)
  calc R * (S * (T * R)) * S = T * (R * R) * (S * S) := by
        simp only [mul_comm, mul_left_comm, mul_assoc]
    _ = T := by rw [Int.units_mul_self, Int.units_mul_self, mul_one, mul_one]

/-- **Janssen's identity** [Janssen 1995, Theorem 3.2]: for a Latin square of order `n`,
`(∏ rows sgn) · (∏ columns sgn) · (∏ symbols sgn) = (-1)^(n(n-1)/2)`. -/
theorem janssen_sign_identity {L : Fin n → Fin n → Fin n} (hL : IsLatin L) :
    (∏ i, ((Perm.sign (rowPerm hL i) : ℤˣ) : ℤ)) * (∏ j, ((Perm.sign (colPerm hL j) : ℤˣ) : ℤ)) *
      (∏ k, ((Perm.sign (symbolRowPerm hL k) : ℤˣ) : ℤ)) = (-1) ^ (n * (n - 1) / 2) := by
  have h := congrArg (fun u : ℤˣ => (u : ℤ)) (janssen_sign_identity_units hL)
  simpa [Units.val_mul, Units.coe_prod] using h

open Classical in
/-- The Alon–Tarsi difference `L_n^e - L_n^o`: the sum over all Latin squares of the product of the signs of the rows
(column ↦ symbol) and of the columns (row ↦ symbol). -/
noncomputable def alonTarsiEvenOdd (n : ℕ) : ℤ :=
  ∑ L : {L : Fin n → Fin n → Fin n // IsLatin L},
    (∏ i, ((Perm.sign (rowPerm L.2 i) : ℤˣ) : ℤ)) * ∏ j, ((Perm.sign (colPerm L.2 j) : ℤˣ) : ℤ)

/-- For a Latin square the row-column sign equals `(-1)^(n(n-1)/2)` times the product of the symbol signs. -/
lemma rowColSign_eq {L : Fin n → Fin n → Fin n} (hL : IsLatin L) :
    (∏ i, ((Perm.sign (rowPerm hL i) : ℤˣ) : ℤ)) * (∏ j, ((Perm.sign (colPerm hL j) : ℤˣ) : ℤ)) =
      (-1) ^ (n * (n - 1) / 2) * ∏ k, ((Perm.sign (symbolRowPerm hL k) : ℤˣ) : ℤ) := by
  have hS : (∏ k, ((Perm.sign (symbolRowPerm hL k) : ℤˣ) : ℤ)) * ∏ k, ((Perm.sign (symbolRowPerm hL k) : ℤˣ) : ℤ)
      = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ => by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  rw [← janssen_sign_identity hL, mul_assoc _ _ (∏ k, _), hS, mul_one]

/-- `L_n^e - L_n^o = (-1)^(n(n-1)/2) D_n`: the Alon–Tarsi difference (rows and columns) is, up to the sign
`(-1)^(n(n-1)/2)`, the signed count `D_n = signedLatinCount n` (symbols). -/
theorem alonTarsiEvenOdd_eq (n : ℕ) :
    alonTarsiEvenOdd n = (-1) ^ (n * (n - 1) / 2) * signedLatinCount n := by
  classical
  unfold alonTarsiEvenOdd signedLatinCount
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun L _ => rowColSign_eq L.2

/-- `L_n^e - L_n^o ≠ 0` iff `D_n ≠ 0`. -/
theorem alonTarsiEvenOdd_ne_zero_iff (n : ℕ) : alonTarsiEvenOdd n ≠ 0 ↔ signedLatinCount n ≠ 0 := by
  rw [alonTarsiEvenOdd_eq]
  constructor
  · intro h h0; exact h (by rw [h0, mul_zero])
  · intro h; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h

end AlonTarsiOrders
