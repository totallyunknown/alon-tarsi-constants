/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# The Cauchy-Binet formula for rectangular matrices

For an `m × n` matrix `A` and an `n × m` matrix `B` over a commutative ring,

  `det(A B) = ∑_S det(A_S) det(B_S)`,

the sum over the `m`-subsets `S` of the columns of `A`, where `A_S` consists of the columns of `A` in `S` and
`B_S` of the rows of `B` in `S`, both in increasing order (`det_mul_rect`).

The proof follows Mathlib's proof of `Matrix.det_mul`: expanding the product gives a sum over maps
`p : Fin m → Fin n`; the terms with non-injective `p` cancel in pairs (`det_mul_rect_aux`), and an injective `p` is
`e_S ∘ τ` for a unique subset `S` (its image, with increasing enumeration `e_S`) and a permutation `τ`.
-/

namespace AlonTarsiConstants

open Finset Equiv Matrix

variable {R : Type*} [CommRing R] {m n : ℕ}

/-- The increasing enumeration of an `m`-subset. -/
noncomputable def subsetEmb (S : {S : Finset (Fin n) // S.card = m}) : Fin m ↪ Fin n :=
  (S.1.orderEmbOfFin S.2).toEmbedding

lemma subsetEmb_mem (S : {S : Finset (Fin n) // S.card = m}) (i : Fin m) : subsetEmb S i ∈ S.1 :=
  S.1.orderEmbOfFin_mem S.2 i

lemma range_subsetEmb (S : {S : Finset (Fin n) // S.card = m}) : Set.range (subsetEmb S) = S.1 :=
  S.1.range_orderEmbOfFin S.2

/-- Terms of a non-injective `p` cancel. -/
lemma det_mul_rect_aux (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) {p : Fin m → Fin n}
    (H : ¬Function.Injective p) :
    ∑ σ : Perm (Fin m), (Perm.sign σ : R) * ∏ x, A (σ x) (p x) * B (p x) x = 0 := by
  obtain ⟨i, j, hpij, hij⟩ : ∃ i j, p i = p j ∧ i ≠ j := by
    simp only [Function.Injective, not_forall] at H
    obtain ⟨i, j, h1, h2⟩ := H
    exact ⟨i, j, h1, h2⟩
  exact sum_involution (fun σ _ => σ * Equiv.swap i j)
    (fun σ _ => by
      have : (∏ x, A (σ x) (p x)) = ∏ x, A ((σ * Equiv.swap i j) x) (p x) :=
        Fintype.prod_equiv (swap i j) _ _ (by simp [apply_swap_eq_self hpij])
      simp [this, Perm.sign_swap hij, prod_mul_distrib])
    (fun σ _ _ => (not_congr mul_swap_eq_iff).mpr hij) (fun _ _ => mem_univ _)
    fun σ _ => mul_swap_involutive i j σ

/-- The subset and the permutation of an injective map. -/
noncomputable def injSubset (p : Fin m → Fin n) (hp : Function.Injective p) :
    {S : Finset (Fin n) // S.card = m} :=
  ⟨univ.image p, by rw [card_image_of_injective _ hp, card_univ, Fintype.card_fin]⟩

lemma mem_injSubset {p : Fin m → Fin n} (hp : Function.Injective p) (i : Fin m) : p i ∈ (injSubset p hp).1 := by
  simp [injSubset]

/-- The permutation `τ` with `p = e_S ∘ τ`. -/
noncomputable def injPerm (p : Fin m → Fin n) (hp : Function.Injective p) : Perm (Fin m) :=
  Equiv.ofBijective (fun i => ((injSubset p hp).1.orderIsoOfFin (injSubset p hp).2).symm
    ⟨p i, mem_injSubset hp i⟩)
    ((Finite.injective_iff_bijective).1 fun i j h => hp (by
      have := congrArg (fun x => ((x : (injSubset p hp).1) : Fin n))
        ((OrderIso.symm _).injective h)
      simpa using this))

lemma subsetEmb_injPerm {p : Fin m → Fin n} (hp : Function.Injective p) (i : Fin m) :
    subsetEmb (injSubset p hp) (injPerm p hp i) = p i := by
  simp only [subsetEmb, injPerm, Equiv.ofBijective_apply, RelEmbedding.coe_toEmbedding]
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

lemma subsetEmb_injPerm' {p : Fin m → Fin n} (hp : Function.Injective p) {S : {S : Finset (Fin n) // S.card = m}}
    (h : injSubset p hp = S) (i : Fin m) : subsetEmb S (injPerm p hp i) = p i := by
  subst h; exact subsetEmb_injPerm hp i

/-- **Cauchy-Binet formula.** `det(A B) = ∑_S det(A_S) det(B_S)` over the `m`-subsets `S` of `Fin n`. -/
theorem det_mul_rect (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) :
    (A * B).det = ∑ S : {S : Finset (Fin n) // S.card = m},
      (A.submatrix id (subsetEmb S)).det * (B.submatrix (subsetEmb S) id).det := by
  classical
  calc (A * B).det = ∑ p : Fin m → Fin n, ∑ σ : Perm (Fin m),
        (Perm.sign σ : R) * ∏ i, A (σ i) (p i) * B (p i) i := by
        simp only [det_apply', mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ]
        rw [Finset.sum_comm]
    _ = ∑ p ∈ univ.filter (fun p : Fin m → Fin n => Function.Injective p), ∑ σ : Perm (Fin m),
        (Perm.sign σ : R) * ∏ i, A (σ i) (p i) * B (p i) i := by
        refine (sum_subset (filter_subset _ _) fun p _ hp => det_mul_rect_aux A B ?_).symm
        simpa using hp
    _ = ∑ St : ({S : Finset (Fin n) // S.card = m} × Perm (Fin m)), ∑ σ : Perm (Fin m),
        (Perm.sign σ : R) * ∏ i, A (σ i) (subsetEmb St.1 (St.2 i)) * B (subsetEmb St.1 (St.2 i)) i := by
        refine sum_bij' (fun p hp => ⟨injSubset p (mem_filter.1 hp).2, injPerm p (mem_filter.1 hp).2⟩)
          (fun St _ => fun i => subsetEmb St.1 (St.2 i)) (fun _ _ => mem_univ _)
          (fun St _ => mem_filter.2 ⟨mem_univ _, (subsetEmb St.1).injective.comp St.2.injective⟩)
          (fun p hp => funext fun i => subsetEmb_injPerm _ i) (fun St _ => ?_) (fun p hp => ?_)
        · obtain ⟨S, τ⟩ := St
          have hS : ∀ hp, injSubset (fun i => subsetEmb S (τ i)) hp = S := by
            intro hp
            apply Subtype.ext
            simp only [injSubset]
            apply Finset.coe_injective
            rw [coe_image, coe_univ, Set.image_univ, ← range_subsetEmb S]
            ext x; simp only [Set.mem_range]
            exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using hj⟩⟩
          have hinj : Function.Injective fun i => subsetEmb S (τ i) := (subsetEmb S).injective.comp τ.injective
          refine Prod.ext (hS hinj) (Equiv.ext fun i => (subsetEmb S).injective ?_)
          exact subsetEmb_injPerm' hinj (hS hinj) i
        · refine sum_congr rfl fun σ _ => ?_
          simp only [subsetEmb_injPerm]
    _ = ∑ S : {S : Finset (Fin n) // S.card = m},
        (A.submatrix id (subsetEmb S)).det * (B.submatrix (subsetEmb S) id).det := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun S _ => ?_
        have hσ : ∀ τ : Perm (Fin m), ∑ σ : Perm (Fin m), (Perm.sign σ : R) *
            ∏ i, A (σ i) (subsetEmb S (τ i)) * B (subsetEmb S (τ i)) i =
            (∏ i, B (subsetEmb S (τ i)) i) * ((Perm.sign τ : R) * (A.submatrix id (subsetEmb S)).det) := fun τ => by
          rw [← det_permute' τ, det_apply', mul_sum]
          refine sum_congr rfl fun σ _ => ?_
          simp only [submatrix_apply, id, prod_mul_distrib]
          ring
        simp only [hσ]
        rw [det_apply' (B.submatrix (subsetEmb S) id), mul_sum]
        refine sum_congr rfl fun τ _ => ?_
        simp only [submatrix_apply, id]
        ring

end AlonTarsiConstants
