/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiConstants.QBound

/-!
# Laplace expansion along a row set and the Cauchy-Schwarz step

Write the generic `(k_1 + k_2) × (k_1 + k_2)` matrix as `X = [Y; Z]` with `k_1` upper and `k_2` lower rows. Then
`X = A B` with `A = diag(Y, Z)` (`k × 2k`) and `B = [I; I]` (`2k × k`), and Cauchy-Binet gives the Laplace expansion

  `det X = ∑_S det(A_S) det(B_S)`,

where `det(A_S) = Δ_(S_1)(Y) Δ_(S_2)(Z)` if the left part `S_1` of `S` has `k_1` elements and `0` otherwise
(`det_Amat_sub`), and `det(B_S) ∈ {0, ±1}` vanishes unless `S_2` is the complement of `S_1` (`det_Bmat_sub`). The
signs of the Laplace expansion are never computed.

For a `(0,1)`-matrix `M` this gives `c_r(M) = ∑_𝒮 ε(𝒮) A_1(𝒮_1) A_2(𝒮_2)` with `|ε(𝒮)| ≤ 1`, and Cauchy-Schwarz gives

  `c_r(M)^2 ≤ Q(N_1) Q(N_2)`  (`sq_detCoeff_le`),

with `N_1, N_2` the upper and lower rows of `M`.
-/

namespace AlonTarsiConstants

open Finset MvPolynomial Matrix Equiv

variable {k1 k2 : ℕ}

/-- The flat polynomial ring in the entries of a `(k_1 + k_2) × (k_1 + k_2)` matrix. -/
abbrev FP (k1 k2 : ℕ) := MvPolynomial (Fin (k1 + k2) × Fin (k1 + k2)) ℤ

/-- `A = diag(Y, Z)`: the upper rows use the left `k` columns, the lower rows the right `k` columns. -/
noncomputable def Amat (k1 k2 : ℕ) : Matrix (Fin (k1 + k2)) (Fin ((k1 + k2) + (k1 + k2))) (FP k1 k2) :=
  fun row col => Fin.addCases
    (fun i : Fin k1 => Fin.addCases (fun c : Fin (k1 + k2) => X (Fin.castAdd k2 i, c)) (fun _ => 0) col)
    (fun i : Fin k2 => Fin.addCases (fun _ => 0) (fun c : Fin (k1 + k2) => X (Fin.natAdd k1 i, c)) col) row

/-- The projection `Fin (k + k) → Fin k` forgetting the half. -/
def proj {k : ℕ} (x : Fin (k + k)) : Fin k := Fin.addCases (fun c => c) (fun c => c) x

/-- `B = [I; I]` over `ℤ`. -/
def BZ (k : ℕ) : Matrix (Fin (k + k)) (Fin k) ℤ := fun col c => if proj col = c then 1 else 0

/-- `B = [I; I]`. -/
noncomputable def Bmat (k1 k2 : ℕ) : Matrix (Fin ((k1 + k2) + (k1 + k2))) (Fin (k1 + k2)) (FP k1 k2) :=
  (BZ (k1 + k2)).map C

lemma Amat_mul_Bmat (k1 k2 : ℕ) : Amat k1 k2 * Bmat k1 k2 = Matrix.mvPolynomialX _ _ ℤ := by
  refine Matrix.ext fun row c => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp only [Bmat, BZ, proj, Matrix.map_apply, apply_ite C, map_one, map_zero, Fin.addCases_left, Fin.addCases_right, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    ite_true, Matrix.mvPolynomialX_apply]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) row
  · simp [Amat, -Fin.natAdd_eq_addNat]
  · simp [Amat, -Fin.natAdd_eq_addNat]

/-! ## The determinants of `B_S` -/

variable {k : ℕ}

lemma proj_castAdd (c : Fin k) : proj (Fin.castAdd k c) = c := by simp [proj]
lemma proj_natAdd (c : Fin k) : proj (Fin.natAdd k c) = c := by simp [proj, -Fin.natAdd_eq_addNat]

lemma det_BZ_sub_eq (S : {S : Finset (Fin (k + k)) // S.card = k}) :
    ((BZ k).submatrix (subsetEmb S) id).det =
      ∑ σ : Perm (Fin k), if ∀ l, proj (subsetEmb S (σ l)) = l then (Perm.sign σ : ℤ) else 0 := by
  rw [det_apply]
  refine sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, id, BZ]
  rw [Fintype.prod_boole]
  split_ifs <;> simp [Units.smul_def]

lemma unique_of_proj (S : {S : Finset (Fin (k + k)) // S.card = k}) {σ σ' : Perm (Fin k)}
    (h : ∀ l, proj (subsetEmb S (σ l)) = l) (h' : ∀ l, proj (subsetEmb S (σ' l)) = l) : σ = σ' := by
  have hsurj : Function.Surjective fun l => proj (subsetEmb S l) := fun l => ⟨σ l, h l⟩
  have hinj := Finite.injective_iff_surjective.2 hsurj
  exact Equiv.ext fun l => hinj ((h l).trans (h' l).symm)

/-- `|det B_S| ≤ 1`. -/
lemma abs_det_BZ_sub_le (S : {S : Finset (Fin (k + k)) // S.card = k}) :
    |((BZ k).submatrix (subsetEmb S) id).det| ≤ 1 := by
  classical
  rw [det_BZ_sub_eq]
  by_cases hex : ∃ σ : Perm (Fin k), ∀ l, proj (subsetEmb S (σ l)) = l
  · obtain ⟨σ, hσ⟩ := hex
    rw [sum_eq_single σ]
    · rw [ite_eq_left hσ]
      rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
    · intro σ' _ hne; rw [ite_eq_right]; intro h; exact hne (unique_of_proj S h hσ)
    · simp
  · rw [sum_eq_zero fun σ _ => ite_eq_right fun h => hex ⟨σ, h⟩]; simp

/-- If `det B_S ≠ 0`, the two halves of `S` are complementary. -/
lemma compl_of_det_BZ_sub_ne_zero (S : {S : Finset (Fin (k + k)) // S.card = k})
    (h : ((BZ k).submatrix (subsetEmb S) id).det ≠ 0) (c : Fin k) :
    Fin.castAdd k c ∈ S.1 ↔ Fin.natAdd k c ∉ S.1 := by
  classical
  rw [det_BZ_sub_eq] at h
  obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero h
  have hP : ∀ l, proj (subsetEmb S (σ l)) = l := by by_contra h'; exact hσ (ite_eq_right h')
  have hsurj : Function.Surjective fun l => proj (subsetEmb S l) := fun l => ⟨σ l, hP l⟩
  have hinj := Finite.injective_iff_surjective.2 hsurj
  have hrange : ∀ x, x ∈ S.1 ↔ ∃ l, subsetEmb S l = x := fun x => by
    rw [← Set.mem_range, range_subsetEmb]; rfl
  constructor
  · intro h1 h2
    obtain ⟨l1, hl1⟩ := (hrange _).1 h1
    obtain ⟨l2, hl2⟩ := (hrange _).1 h2
    have : l1 = l2 := hinj (by simp only [hl1, hl2, proj_castAdd, proj_natAdd])
    subst this
    rw [hl1] at hl2
    exact absurd hl2 (by
      intro h; have := congrArg Fin.val h; simp at this; omega)
  · intro h2
    obtain ⟨l, hl⟩ := hsurj c
    refine (hrange _).2 ⟨l, ?_⟩
    simp only at hl
    have hmem : subsetEmb S l ∈ S.1 := subsetEmb_mem S l
    revert hl hmem
    refine Fin.addCases (fun c' => ?_) (fun c' => ?_) (subsetEmb S l)
    · intro hl _; rw [proj_castAdd] at hl; rw [hl]
    · intro hl hmem; rw [proj_natAdd] at hl; rw [hl] at hmem; exact absurd hmem h2

/-! ## The determinants of `A_S` -/

/-- The left half `S_1` of `S`, as a subset of `Fin k`. -/
def leftPart (S : Finset (Fin (k + k))) : Finset (Fin k) := univ.filter fun c => Fin.castAdd k c ∈ S

/-- The right half `S_2` of `S`. -/
def rightPart (S : Finset (Fin (k + k))) : Finset (Fin k) := univ.filter fun c => Fin.natAdd k c ∈ S

lemma card_left_add_right (S : Finset (Fin (k + k))) : (leftPart S).card + (rightPart S).card = S.card := by
  classical
  rw [leftPart, rightPart, card_filter, card_filter, ← Fin.sum_univ_add (f := fun x => if x ∈ S then 1 else 0),
    ← card_filter, filter_mem_eq_inter, univ_inter]

/-- The upper-row variables inside all variables. -/
def topVar (k1 k2 : ℕ) (v : Fin k1 × Fin (k1 + k2)) : Fin (k1 + k2) × Fin (k1 + k2) := (Fin.castAdd k2 v.1, v.2)

/-- The lower-row variables inside all variables. -/
def botVar (k1 k2 : ℕ) (v : Fin k2 × Fin (k1 + k2)) : Fin (k1 + k2) × Fin (k1 + k2) := (Fin.natAdd k1 v.1, v.2)

/-- Rename the upper-row variables into the flat ring. -/
noncomputable def renameTop (k1 k2 : ℕ) : MvPolynomial (Fin k1 × Fin (k1 + k2)) ℤ →ₐ[ℤ] FP k1 k2 :=
  rename (topVar k1 k2)

/-- Rename the lower-row variables into the flat ring. -/
noncomputable def renameBot (k1 k2 : ℕ) : MvPolynomial (Fin k2 × Fin (k1 + k2)) ℤ →ₐ[ℤ] FP k1 k2 :=
  rename (botVar k1 k2)

lemma Amat_ne_zero {row : Fin (k1 + k2)} {col : Fin ((k1 + k2) + (k1 + k2))} (h : Amat k1 k2 row col ≠ 0) :
    (row.val < k1 ↔ col.val < k1 + k2) := by
  revert h
  refine Fin.addCases (fun i => ?_) (fun i => ?_) row <;> refine Fin.addCases (fun c => ?_) (fun c => ?_) col <;>
    intro h <;> simp_all [Amat, -Fin.natAdd_eq_addNat]

/-- `det(A_S) = 0` unless the left half of `S` has `k_1` elements. -/
lemma det_Amat_sub_eq_zero (S : {S : Finset (Fin ((k1 + k2) + (k1 + k2))) // S.card = k1 + k2})
    (h : (leftPart S.1).card ≠ k1) : ((Amat k1 k2).submatrix id (subsetEmb S)).det = 0 := by
  classical
  rw [det_apply]
  refine sum_eq_zero fun σ _ => ?_
  by_contra hne
  have hprod : ∏ l, (Amat k1 k2).submatrix id (subsetEmb S) (σ l) l ≠ 0 := by
    intro h0; apply hne; rw [h0, smul_zero]
  have hσ : ∀ l, ((σ l).val < k1 ↔ (subsetEmb S l).val < k1 + k2) := fun l =>
    Amat_ne_zero (prod_ne_zero_iff.1 hprod l (mem_univ l))
  set L := univ.filter fun l => (subsetEmb S l).val < k1 + k2
  have hT : (univ.filter fun row : Fin (k1 + k2) => row.val < k1).card = k1 := by
    rw [show (univ.filter fun row : Fin (k1 + k2) => row.val < k1) = univ.map (Fin.castAddEmb k2) by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castAddEmb_apply]
      exact ⟨fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.isLt⟩]
    simp
  have hL1 : L.card ≤ k1 := by
    refine (card_le_card_of_injOn σ (fun l hl => ?_) (fun a _ b _ hab => σ.injective hab)).trans hT.le
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, L] at hl ⊢
    exact (hσ l).2 hl
  have hL2 : (univ \ L).card ≤ k2 := by
    have hT2 : (univ.filter fun row : Fin (k1 + k2) => ¬ row.val < k1).card = k2 := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (k1 + k2)))) (fun row => row.val < k1)
      rw [hT, card_univ, Fintype.card_fin] at this; omega
    refine (card_le_card_of_injOn σ (fun l hl => ?_) (fun a _ b _ hab => σ.injective hab)).trans hT2.le
    simp only [coe_sdiff, coe_univ, coe_filter, Set.mem_sdiff, Set.mem_univ, Set.mem_ofPred_eq, true_and, L] at hl ⊢
    exact ⟨mem_univ _, fun h' => hl ⟨mem_univ _, (hσ l).1 h'⟩⟩
  have hLc : (univ \ L).card = k1 + k2 - L.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hLS : L.card = (leftPart S.1).card := by
    have heq : L.map (subsetEmb S) = (leftPart S.1).map (Fin.castAddEmb (k1 + k2)) := by
      ext x
      simp only [L, leftPart, mem_map, mem_filter, mem_univ, true_and, Fin.castAddEmb_apply]
      constructor
      · rintro ⟨l, hl, rfl⟩
        have hc : Fin.castAdd (k1 + k2) (⟨(subsetEmb S l).val, hl⟩ : Fin (k1 + k2)) = subsetEmb S l := Fin.ext rfl
        exact ⟨_, by rw [hc]; exact subsetEmb_mem S l, hc⟩
      · rintro ⟨c, hc, rfl⟩
        have : Fin.castAdd (k1 + k2) c ∈ Set.range (subsetEmb S) := by rw [range_subsetEmb]; exact hc
        obtain ⟨l, hl⟩ := this
        exact ⟨l, by rw [hl]; exact c.isLt, hl⟩
    have := congrArg card heq
    simpa only [card_map] using this
  omega

lemma subsetEmb_strictMono {n m : ℕ} (S : {S : Finset (Fin n) // S.card = m}) : StrictMono (subsetEmb S) :=
  (S.1.orderEmbOfFin S.2).strictMono

/-- If the left half of `S` has `k_1` elements, the increasing enumeration of `S` first runs through the left half,
then through the right half. -/
lemma subsetEmb_split (S : {S : Finset (Fin ((k1 + k2) + (k1 + k2))) // S.card = k1 + k2})
    (h1 : (leftPart S.1).card = k1) (h2 : (rightPart S.1).card = k2) :
    (Fin.addCases (fun j : Fin k1 => Fin.castAdd (k1 + k2) (subsetEmb ⟨leftPart S.1, h1⟩ j))
      (fun j : Fin k2 => Fin.natAdd (k1 + k2) (subsetEmb ⟨rightPart S.1, h2⟩ j)) : Fin (k1 + k2) → _) =
      subsetEmb S := by
  refine orderEmbOfFin_unique S.2 (fun x => ?_) (fun a b hab => ?_)
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) x
    · rw [Fin.addCases_left]
      have := subsetEmb_mem ⟨leftPart S.1, h1⟩ j
      simp only [leftPart, mem_filter] at this; exact this.2
    · rw [Fin.addCases_right]
      have := subsetEmb_mem ⟨rightPart S.1, h2⟩ j
      simp only [rightPart, mem_filter] at this; exact this.2
  · revert hab
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;> refine Fin.addCases (fun b => ?_) (fun b => ?_) b <;>
      intro hab <;> simp only [Fin.addCases_left, Fin.addCases_right] <;>
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hab ⊢
    · exact subsetEmb_strictMono ⟨leftPart S.1, h1⟩ (Fin.lt_def.2 hab)
    · have := (subsetEmb ⟨leftPart S.1, h1⟩ a).isLt; omega
    · omega
    · have := subsetEmb_strictMono ⟨rightPart S.1, h2⟩ (Fin.lt_def.2 (by omega : a.val < b.val))
      rw [Fin.lt_def] at this; omega

lemma subsetEmb_castAdd (S : {S : Finset (Fin ((k1 + k2) + (k1 + k2))) // S.card = k1 + k2})
    (h1 : (leftPart S.1).card = k1) (h2 : (rightPart S.1).card = k2) (j : Fin k1) :
    subsetEmb S (Fin.castAdd k2 j) = Fin.castAdd (k1 + k2) (subsetEmb ⟨leftPart S.1, h1⟩ j) := by
  rw [← subsetEmb_split S h1 h2]; exact Fin.addCases_left j

lemma subsetEmb_natAdd (S : {S : Finset (Fin ((k1 + k2) + (k1 + k2))) // S.card = k1 + k2})
    (h1 : (leftPart S.1).card = k1) (h2 : (rightPart S.1).card = k2) (j : Fin k2) :
    subsetEmb S (Fin.natAdd k1 j) = Fin.natAdd (k1 + k2) (subsetEmb ⟨rightPart S.1, h2⟩ j) := by
  rw [← subsetEmb_split S h1 h2]; exact Fin.addCases_right j

/-- `det(A_S) = Δ_(S_1)(Y) Δ_(S_2)(Z)` if the halves of `S` have `k_1` and `k_2` elements. -/
lemma det_Amat_sub (S : {S : Finset (Fin ((k1 + k2) + (k1 + k2))) // S.card = k1 + k2})
    (h1 : (leftPart S.1).card = k1) (h2 : (rightPart S.1).card = k2) :
    ((Amat k1 k2).submatrix id (subsetEmb S)).det =
      renameTop k1 k2 (minorZ k1 (k1 + k2) ⟨leftPart S.1, h1⟩) *
        renameBot k1 k2 (minorZ k2 (k1 + k2) ⟨rightPart S.1, h2⟩) := by
  rw [minorZ, minorZ, AlgHom.map_det, AlgHom.map_det, ← det_fromBlocks_zero₂₁ _ 0,
    ← det_reindex_self finSumFinEquiv]
  congr 1
  refine Matrix.ext fun row col => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) row <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) col
  · simp [subsetEmb_castAdd S h1 h2, Amat, renameTop, topVar, -Fin.natAdd_eq_addNat]
  · simp [subsetEmb_natAdd S h1 h2, Amat, -Fin.natAdd_eq_addNat]
  · simp [subsetEmb_castAdd S h1 h2, Amat, -Fin.natAdd_eq_addNat]
  · simp [subsetEmb_natAdd S h1 h2, Amat, renameBot, botVar, -Fin.natAdd_eq_addNat]

/-! ## Coefficients of products in disjoint sets of variables -/

/-- The coefficient of `p(x_(f_1)) q(x_(f_2))` when `f_1, f_2` split the variables. -/
lemma coeff_rename_mul_rename {σ₁ σ₂ τ R : Type*} [CommSemiring R] {f₁ : σ₁ → τ} {f₂ : σ₂ → τ}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) (hdisj : ∀ a b, f₁ a ≠ f₂ b)
    (hcov : ∀ v, (∃ a, f₁ a = v) ∨ ∃ b, f₂ b = v) (p : MvPolynomial σ₁ R) (q : MvPolynomial σ₂ R)
    (m : τ →₀ ℕ) :
    (rename f₁ p * rename f₂ q).coeff m =
      p.coeff (m.comapDomain f₁ hf₁.injOn) * q.coeff (m.comapDomain f₂ hf₂.injOn) := by
  classical
  set d₁ := m.comapDomain f₁ hf₁.injOn
  set d₂ := m.comapDomain f₂ hf₂.injOn
  have hm : d₁.mapDomain f₁ + d₂.mapDomain f₂ = m := by
    ext v
    rcases hcov v with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hf₁,
        Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨b, hb⟩; exact hdisj a b hb.symm), add_zero]
      rfl
    · rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hf₂,
        Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨a, ha⟩; exact hdisj a b ha), zero_add]
      rfl
  rw [coeff_mul, sum_eq_single (d₁.mapDomain f₁, d₂.mapDomain f₂)]
  · rw [coeff_rename_mapDomain _ hf₁, coeff_rename_mapDomain _ hf₂]
  · rintro ⟨x₁, x₂⟩ hx hne
    by_contra h0
    obtain ⟨u₁, rfl, -⟩ := coeff_rename_ne_zero _ _ _ (left_ne_zero_of_mul h0)
    obtain ⟨u₂, rfl, -⟩ := coeff_rename_ne_zero _ _ _ (right_ne_zero_of_mul h0)
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    apply hne
    have h1 : u₁ = d₁ := by
      ext a
      rw [Finsupp.comapDomain_apply, ← hx, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hf₁,
        Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨b, hb⟩; exact hdisj a b hb.symm), add_zero]
    have h2 : u₂ = d₂ := by
      ext b
      rw [Finsupp.comapDomain_apply, ← hx, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hf₂,
        Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨a, ha⟩; exact hdisj a b ha), zero_add]
    rw [h1, h2]
  · intro h; exact absurd (HasAntidiagonal.mem_antidiagonal.2 hm) h

/-! ## Halves of `S` determine `S` when `det(B_S) ≠ 0` -/

lemma eq_of_leftPart_eq {S S' : {S : Finset (Fin (k + k)) // S.card = k}}
    (hS : ((BZ k).submatrix (subsetEmb S) id).det ≠ 0) (hS' : ((BZ k).submatrix (subsetEmb S') id).det ≠ 0)
    (h : leftPart S.1 = leftPart S'.1) : S = S' := by
  have hl : ∀ c, Fin.castAdd k c ∈ S.1 ↔ Fin.castAdd k c ∈ S'.1 := fun c => by
    have := congrArg (c ∈ ·) h
    simpa [leftPart] using this
  refine Subtype.ext (Finset.ext fun x => ?_)
  refine Fin.addCases (fun c => ?_) (fun c => ?_) x
  · exact hl c
  · rw [← not_iff_not, ← compl_of_det_BZ_sub_ne_zero S hS, ← compl_of_det_BZ_sub_ne_zero S' hS']
    exact hl c

lemma eq_of_rightPart_eq {S S' : {S : Finset (Fin (k + k)) // S.card = k}}
    (hS : ((BZ k).submatrix (subsetEmb S) id).det ≠ 0) (hS' : ((BZ k).submatrix (subsetEmb S') id).det ≠ 0)
    (h : rightPart S.1 = rightPart S'.1) : S = S' := by
  have hr : ∀ c, Fin.natAdd k c ∈ S.1 ↔ Fin.natAdd k c ∈ S'.1 := fun c => by
    have := congrArg (c ∈ ·) h
    simpa [rightPart, -Fin.natAdd_eq_addNat] using this
  refine Subtype.ext (Finset.ext fun x => ?_)
  refine Fin.addCases (fun c => ?_) (fun c => ?_) x
  · rw [compl_of_det_BZ_sub_ne_zero S hS, compl_of_det_BZ_sub_ne_zero S' hS', hr c]
  · exact hr c

/-! ## The Cauchy-Schwarz step -/

lemma topVar_injective : Function.Injective (topVar k1 k2) := fun a b h => by
  simp only [topVar, Prod.mk.injEq] at h
  exact Prod.ext (Fin.castAdd_injective _ _ h.1) h.2

lemma botVar_injective : Function.Injective (botVar k1 k2) := fun a b h => by
  simp only [botVar, Prod.mk.injEq] at h
  exact Prod.ext (Fin.natAdd_injective _ _ h.1) h.2

lemma topVar_ne_botVar (a : Fin k1 × Fin (k1 + k2)) (b : Fin k2 × Fin (k1 + k2)) : topVar k1 k2 a ≠ botVar k1 k2 b := by
  intro h
  have := congrArg (fun v => v.1.val) h
  simp only [topVar, botVar, Fin.val_castAdd, Fin.val_natAdd] at this
  have := a.1.isLt; omega

lemma topVar_or_botVar (v : Fin (k1 + k2) × Fin (k1 + k2)) :
    (∃ a, topVar k1 k2 a = v) ∨ ∃ b, botVar k1 k2 b = v := by
  obtain ⟨i, c⟩ := v
  revert c
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> intro c
  · exact Or.inl ⟨(i, c), rfl⟩
  · exact Or.inr ⟨(i, c), rfl⟩

/-- The upper `k_1` rows of `M`, as an exponent. -/
noncomputable def topExp (M : Matrix (Fin (k1 + k2)) (Fin (k1 + k2)) ℕ) : Fin k1 × Fin (k1 + k2) →₀ ℕ :=
  (expOf M).comapDomain (topVar k1 k2) topVar_injective.injOn

/-- The lower `k_2` rows of `M`, as an exponent. -/
noncomputable def botExp (M : Matrix (Fin (k1 + k2)) (Fin (k1 + k2)) ℕ) : Fin k2 × Fin (k1 + k2) →₀ ℕ :=
  (expOf M).comapDomain (botVar k1 k2) botVar_injective.injOn

@[simp] lemma topExp_apply (M : Matrix (Fin (k1 + k2)) (Fin (k1 + k2)) ℕ) (v : Fin k1 × Fin (k1 + k2)) :
    topExp M v = M (Fin.castAdd k2 v.1) v.2 := rfl

@[simp] lemma botExp_apply (M : Matrix (Fin (k1 + k2)) (Fin (k1 + k2)) ℕ) (v : Fin k2 × Fin (k1 + k2)) :
    botExp M v = M (Fin.natAdd k1 v.1) v.2 := rfl

/-- Some `n`-subset of `Fin k`. -/
noncomputable def someK (n k : ℕ) (h : n ≤ k) : {K : Finset (Fin k) // K.card = n} :=
  ⟨(exists_subset_card_eq (s := (univ : Finset (Fin k))) (by simpa using h)).choose,
    (exists_subset_card_eq (s := (univ : Finset (Fin k))) (by simpa using h)).choose_spec.2⟩

/-- The left half of `S` as a `k_1`-subset (a fixed one if the size is wrong). -/
noncomputable def lk (S : Finset (Fin ((k1 + k2) + (k1 + k2)))) : {K : Finset (Fin (k1 + k2)) // K.card = k1} :=
  if h : (leftPart S).card = k1 then ⟨_, h⟩ else someK k1 (k1 + k2) (by omega)

/-- The right half of `S` as a `k_2`-subset (a fixed one if the size is wrong). -/
noncomputable def rk (S : Finset (Fin ((k1 + k2) + (k1 + k2)))) : {K : Finset (Fin (k1 + k2)) // K.card = k2} :=
  if h : (rightPart S).card = k2 then ⟨_, h⟩ else someK k2 (k1 + k2) (by omega)

/-- `det(B_S)`. -/
noncomputable def detB (S : {S : Finset (Fin ((k1 + k2) + (k1 + k2))) // S.card = k1 + k2}) : ℤ :=
  ((BZ (k1 + k2)).submatrix (subsetEmb S) id).det

/-- **Laplace expansion** (without signs): `det X = ∑_S det(B_S) det(A_S)`. -/
lemma detX_eq_laplace (k1 k2 : ℕ) : detX (k1 + k2) =
    ∑ S : {S : Finset (Fin ((k1 + k2) + (k1 + k2))) // S.card = k1 + k2},
      C (detB S) * ((Amat k1 k2).submatrix id (subsetEmb S)).det := by
  rw [detX, ← Amat_mul_Bmat, det_mul_rect]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_comm, detB, RingHom.map_det]
  rfl

lemma detCoeff_eq_sum_laplace (r : ℕ) (M : Matrix (Fin (k1 + k2)) (Fin (k1 + k2)) ℕ) :
    detCoeff r M = ∑ 𝒮 : Fin r → {S : Finset (Fin ((k1 + k2) + (k1 + k2))) // S.card = k1 + k2},
      (∏ s, detB (𝒮 s)) * (∏ s, ((Amat k1 k2).submatrix id (subsetEmb (𝒮 s))).det).coeff (expOf M) := by
  rw [detCoeff, detX_eq_laplace, Fintype.sum_pow, coeff_sum]
  refine sum_congr rfl fun 𝒮 _ => ?_
  rw [prod_mul_distrib, ← map_prod, coeff_C_mul]

theorem sq_detCoeff_le (r : ℕ) (M : Matrix (Fin (k1 + k2)) (Fin (k1 + k2)) ℕ) :
    detCoeff r M ^ 2 ≤ Qsum k1 (k1 + k2) r (topExp M) * Qsum k2 (k1 + k2) r (botExp M) := by
  classical
  set T := {S : Finset (Fin ((k1 + k2) + (k1 + k2))) // S.card = k1 + k2}
  set ε : (Fin r → T) → ℤ := fun 𝒮 => ∏ s, detB (𝒮 s)
  set F1 : (Fin r → T) → Fin r → {K : Finset (Fin (k1 + k2)) // K.card = k1} := fun 𝒮 s => lk (𝒮 s).1
  set F2 : (Fin r → T) → Fin r → {K : Finset (Fin (k1 + k2)) // K.card = k2} := fun 𝒮 s => rk (𝒮 s).1
  set a1 := fun 𝒮 => coeffA k1 (k1 + k2) r (topExp M) (F1 𝒮)
  set a2 := fun 𝒮 => coeffA k2 (k1 + k2) r (botExp M) (F2 𝒮)
  set G := univ.filter fun 𝒮 : Fin r → T => ε 𝒮 ≠ 0 ∧ ∀ s, (leftPart (𝒮 s).1).card = k1
  have hright : ∀ S : T, (leftPart S.1).card = k1 → (rightPart S.1).card = k2 := fun S h => by
    have := card_left_add_right S.1; rw [S.2] at this; omega
  -- the expansion
  have hexp : detCoeff r M = ∑ 𝒮 ∈ G, (ε 𝒮 * a1 𝒮) * a2 𝒮 := by
    rw [detCoeff_eq_sum_laplace, sum_filter]
    refine sum_congr rfl fun 𝒮 _ => ?_
    split_ifs with hG
    · have hp : ∏ s, ((Amat k1 k2).submatrix id (subsetEmb (𝒮 s))).det =
          renameTop k1 k2 (∏ s, minorZ k1 (k1 + k2) (F1 𝒮 s)) *
            renameBot k1 k2 (∏ s, minorZ k2 (k1 + k2) (F2 𝒮 s)) := by
        rw [map_prod, map_prod, ← prod_mul_distrib]
        refine prod_congr rfl fun s _ => ?_
        have h1 := hG.2 s
        have h2 := hright (𝒮 s) h1
        simp only [F1, F2, lk, rk, dite_eq_left h1, dite_eq_left h2]
        exact det_Amat_sub (𝒮 s) h1 h2
      rw [hp, renameTop, renameBot, coeff_rename_mul_rename topVar_injective botVar_injective topVar_ne_botVar
        topVar_or_botVar, mul_assoc]
      rfl
    · by_cases hε : ε 𝒮 = 0
      · simp only [ε] at hε; rw [hε, zero_mul]
      · obtain ⟨s, hs⟩ : ∃ s, (leftPart (𝒮 s).1).card ≠ k1 := by
          by_contra h; push Not at h; exact hG ⟨hε, h⟩
        rw [prod_eq_zero (f := fun s => ((Amat k1 k2).submatrix id (subsetEmb (𝒮 s))).det) (mem_univ s)
          (det_Amat_sub_eq_zero (𝒮 s) hs)]
        simp
  -- injectivity
  have hdet : ∀ 𝒮 ∈ G, ∀ s, detB (𝒮 s) ≠ 0 := fun 𝒮 h𝒮 s =>
    prod_ne_zero_iff.1 (mem_filter.1 h𝒮).2.1 s (mem_univ s)
  have hinj1 : Set.InjOn F1 G := fun 𝒮 h𝒮 𝒮' h𝒮' h => funext fun s => by
    have h1 := (mem_filter.1 h𝒮).2.2 s
    have h1' := (mem_filter.1 h𝒮').2.2 s
    have := congrArg Subtype.val (congrFun h s)
    simp only [F1, lk, dite_eq_left h1, dite_eq_left h1'] at this
    exact eq_of_leftPart_eq (hdet 𝒮 h𝒮 s) (hdet 𝒮' h𝒮' s) this
  have hinj2 : Set.InjOn F2 G := fun 𝒮 h𝒮 𝒮' h𝒮' h => funext fun s => by
    have h2 := hright _ ((mem_filter.1 h𝒮).2.2 s)
    have h2' := hright _ ((mem_filter.1 h𝒮').2.2 s)
    have := congrArg Subtype.val (congrFun h s)
    simp only [F2, rk, dite_eq_left h2, dite_eq_left h2'] at this
    exact eq_of_rightPart_eq (hdet 𝒮 h𝒮 s) (hdet 𝒮' h𝒮' s) this
  have hε1 : ∀ 𝒮, ε 𝒮 ^ 2 ≤ 1 := fun 𝒮 => by
    rw [sq_le_one_iff_abs_le_one, abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun s _ => abs_det_BZ_sub_le (𝒮 s)
  have hQ1 : ∑ 𝒮 ∈ G, (ε 𝒮 * a1 𝒮) ^ 2 ≤ Qsum k1 (k1 + k2) r (topExp M) := by
    calc ∑ 𝒮 ∈ G, (ε 𝒮 * a1 𝒮) ^ 2 ≤ ∑ 𝒮 ∈ G, a1 𝒮 ^ 2 := sum_le_sum fun 𝒮 _ => by
          rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (hε1 𝒮)
      _ = ∑ 𝒦 ∈ G.image F1, coeffA k1 (k1 + k2) r (topExp M) 𝒦 ^ 2 := (sum_image (f := fun 𝒦 => coeffA k1 (k1 + k2) r (topExp M) 𝒦 ^ 2) hinj1).symm
      _ ≤ Qsum k1 (k1 + k2) r (topExp M) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have hQ2 : ∑ 𝒮 ∈ G, a2 𝒮 ^ 2 ≤ Qsum k2 (k1 + k2) r (botExp M) := by
    calc ∑ 𝒮 ∈ G, a2 𝒮 ^ 2 = ∑ 𝒦 ∈ G.image F2, coeffA k2 (k1 + k2) r (botExp M) 𝒦 ^ 2 :=
          (sum_image (f := fun 𝒦 => coeffA k2 (k1 + k2) r (botExp M) 𝒦 ^ 2) hinj2).symm
      _ ≤ Qsum k2 (k1 + k2) r (botExp M) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  rw [hexp]
  exact (sum_mul_sq_le_sq_mul_sq G _ _).trans
    (mul_le_mul hQ1 hQ2 (sum_nonneg fun _ _ => sq_nonneg _) ((sum_nonneg fun _ _ => sq_nonneg _).trans hQ1))

end AlonTarsiConstants
