/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiConstants.Fischer

/-!
# Polynomials invariant under left multiplication by transvections

Let `F` be a polynomial in the entries of an `n × n` matrix `W` (`n ≥ 1`) over `ℂ`, homogeneous of degree `n m`,
with `F(T W) = F(W)` for every transvection `T = 1 + c E_ij` (`i ≠ j`). Then

  `F = F(1) det(W)^m`  (`eq_C_mul_detC_pow`).

Proof: `F` is also invariant under diagonal matrices of determinant `1`, since `diag(a, a⁻¹)` (in two coordinates)
is a product of six transvections (`diag2_eq`). For invertible `W` choose `μ` with `μ^n = det W`; then
`μ⁻¹ W = L D L'` with `L, L'` products of transvections and `D` diagonal of determinant `1`
(`Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec`), so
`F(W) = μ^(nm) F(L D L') = det(W)^m F(1)`. Finally `(F - F(1) det^m) det` vanishes everywhere, hence is `0`.

The left multiplication `F ↦ F(g ·)` is the linear substitution `leftMul g` (`ev_leftMul`), and
`leftMul g (det) = det(g) det` (`leftMul_detC`).
-/

namespace AlonTarsiConstants

open Finset MvPolynomial Matrix

variable {n : ℕ}

/-- The polynomial ring in the entries of an `n × n` matrix. -/
abbrev MatPoly (n : ℕ) := MvPolynomial (Fin n × Fin n) ℂ

/-- `det W` as a polynomial. -/
noncomputable def detC (n : ℕ) : MatPoly n := (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det

/-- Evaluation of a polynomial at a matrix. -/
noncomputable def ev (A : Matrix (Fin n) (Fin n) ℂ) (p : MatPoly n) : ℂ := eval (fun w => A w.1 w.2) p

lemma ev_detC (A : Matrix (Fin n) (Fin n) ℂ) : ev A (detC n) = A.det := by
  rw [ev, detC, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.mvPolynomialX]

/-- The coefficient matrix of `W ↦ g W`. -/
def leftMat (g : Matrix (Fin n) (Fin n) ℂ) (v u : Fin n × Fin n) : ℂ := if v.2 = u.2 then g v.1 u.1 else 0

/-- `F ↦ F(g ·)`. -/
noncomputable def leftMul (g : Matrix (Fin n) (Fin n) ℂ) : MatPoly n →ₐ[ℂ] MatPoly n := lsubst (leftMat g)

lemma leftMul_X (g : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    leftMul g (X (i, j)) = ∑ l, C (g i l) * X (l, j) := by
  rw [leftMul, lsubst_X, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_eq_single j]
  · simp [leftMat]
  · intro j' _ hj; simp [leftMat, Ne.symm hj]
  · simp

lemma ev_leftMul (g A : Matrix (Fin n) (Fin n) ℂ) (p : MatPoly n) : ev A (leftMul g p) = ev (g * A) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [ev, leftMul, lsubst]
  | add p q hp hq => simp only [map_add, ev] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    obtain ⟨i, j⟩ := v
    simp only [map_mul, ev] at hp ⊢
    rw [hp, leftMul_X]
    simp [Matrix.mul_apply]

lemma leftMul_detC (g : Matrix (Fin n) (Fin n) ℂ) : leftMul g (detC n) = C g.det * detC n := by
  rw [detC, AlgHom.map_det]
  have : (leftMul g).mapMatrix (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ) =
      (g.map C) * Matrix.mvPolynomialX (Fin n) (Fin n) ℂ := by
    ext i j
    simp [Matrix.mvPolynomialX, leftMul_X, Matrix.mul_apply]
  rw [this, det_mul, RingHom.map_det C g]
  rfl

/-- Homogeneous polynomials scale: `F(c W) = c^d F(W)`. -/
lemma ev_smul_of_isHomogeneous {F : MatPoly n} {d : ℕ} (hF : F.IsHomogeneous d) (c : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) : ev (c • A) F = c ^ d * ev A F := by
  rw [ev, ev, F.as_sum, map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun α hα => ?_
  rw [eval_monomial, eval_monomial]
  have hdeg : ∑ v ∈ α.support, α v = d := by
    have := hF (mem_support_iff.1 hα)
    rw [Finsupp.weight_apply, Finsupp.sum] at this
    simpa using this
  simp only [Matrix.smul_apply, smul_eq_mul, Finsupp.prod, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, hdeg]
  ring

/-! ## Transvections and diagonal matrices -/

lemma transvection_apply' (i j : Fin n) (c : ℂ) (k l : Fin n) :
    transvection i j c k l = (if k = l then 1 else 0) + (if k = i then if l = j then c else 0 else 0) := by
  simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  congr 1
  by_cases h1 : k = i
  · by_cases h2 : l = j
    · simp [h1, h2]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 h.2.symm)]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1.symm)]

/-- `diag(a, a⁻¹)` in the coordinates `i, j` is a product of six transvections. -/
lemma diag2_eq (i j : Fin n) (hij : i ≠ j) (a : ℂ) (ha : a ≠ 0) :
    diagonal (Function.update (Function.update (1 : Fin n → ℂ) i a) j a⁻¹) =
      transvection i j a * transvection j i (-a⁻¹) * transvection i j a *
        transvection i j (-1) * transvection j i 1 * transvection i j (-1) := by
  ext k l
  simp only [Matrix.mul_apply, transvection_apply', add_mul, mul_add, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hji : j ≠ i := Ne.symm hij
  split_ifs <;> subst_vars <;> simp_all

/-- `F(g W) = F(W)` for all `W`. -/
def LeftInv (F : MatPoly n) (g : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ A, ev (g * A) F = ev A F

variable {F : MatPoly n}

lemma LeftInv.mul {g h : Matrix (Fin n) (Fin n) ℂ} (h1 : LeftInv F g) (h2 : LeftInv F h) : LeftInv F (g * h) :=
  fun A => by rw [Matrix.mul_assoc, h1, h2]

lemma leftInv_list (hT : ∀ t : TransvectionStruct (Fin n) ℂ, LeftInv F t.toMatrix)
    (L : List (TransvectionStruct (Fin n) ℂ)) : LeftInv F (L.map TransvectionStruct.toMatrix).prod := by
  induction L with
  | nil => intro A; simp
  | cons t L ih => rw [List.map_cons, List.prod_cons]; exact (hT t).mul ih

lemma leftInv_transvection (hT : ∀ t : TransvectionStruct (Fin n) ℂ, LeftInv F t.toMatrix) (i j : Fin n)
    (hij : i ≠ j) (c : ℂ) : LeftInv F (transvection i j c) := hT ⟨i, j, hij, c⟩

lemma leftInv_diag2 (hT : ∀ t : TransvectionStruct (Fin n) ℂ, LeftInv F t.toMatrix) (i j : Fin n) (hij : i ≠ j)
    (a : ℂ) (ha : a ≠ 0) : LeftInv F (diagonal (Function.update (Function.update (1 : Fin n → ℂ) i a) j a⁻¹)) := by
  have t1 := leftInv_transvection hT i j hij
  have t2 := leftInv_transvection hT j i (Ne.symm hij)
  rw [diag2_eq i j hij a ha]
  exact (((((t1 a).mul (t2 _)).mul (t1 a)).mul (t1 _)).mul (t2 1)).mul (t1 _)

/-- Invariance under diagonal matrices of determinant `1`. -/
lemma leftInv_diagonal (hT : ∀ t : TransvectionStruct (Fin n) ℂ, LeftInv F t.toMatrix) (hn : 0 < n)
    (d : Fin n → ℂ) (hd : ∏ k, d k = 1) : LeftInv F (diagonal d) := by
  set i0 : Fin n := ⟨0, hn⟩
  have hd0 : ∀ k, d k ≠ 0 := fun k h => by
    have := prod_eq_zero (mem_univ k) h (f := d); rw [hd] at this; exact one_ne_zero this
  set e : Fin n → Fin n → ℂ := fun k => Function.update (Function.update (1 : Fin n → ℂ) k (d k)) i0 (d k)⁻¹
  have he : d = ∏ k ∈ univ.erase i0, e k := by
    funext m
    rw [Finset.prod_apply]
    by_cases hm : m = i0
    · subst hm
      simp only [e, Function.update_self]
      rw [prod_inv_distrib]
      have := hd
      rw [← mul_prod_erase univ d (mem_univ i0)] at this
      exact eq_inv_of_mul_eq_one_left this
    · rw [prod_eq_single m]
      · simp [e, hm]
      · intro k hk hkm; simp [e, hm, Ne.symm hkm]
      · intro h; exact absurd (mem_erase.2 ⟨hm, mem_univ m⟩) h
  have key : ∀ s : Finset (Fin n), (∀ k ∈ s, k ≠ i0) → LeftInv F (diagonal (∏ k ∈ s, e k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ A; simp
    | insert a s ha ih =>
      intro hs
      have hdm : diagonal (e a * ∏ k ∈ s, e k) = diagonal (e a) * diagonal (∏ k ∈ s, e k) := by
        rw [diagonal_mul_diagonal]; rfl
      rw [prod_insert ha, hdm]
      exact (leftInv_diag2 hT a i0 (hs a (mem_insert_self a s)) (d a) (hd0 a)).mul
        (ih fun k hk => hs k (mem_insert_of_mem hk))
  rw [he]
  exact key _ fun k hk => (mem_erase.1 hk).1

/-- **Invariant polynomials.** If `F` is homogeneous of degree `n m` (`n ≥ 1`) and invariant under left
multiplication by transvections, then `F = F(1) det^m`. -/
theorem eq_C_mul_detC_pow (hn : 0 < n) {m : ℕ} (hF : F.IsHomogeneous (n * m))
    (hT : ∀ t : TransvectionStruct (Fin n) ℂ, leftMul t.toMatrix F = F) :
    F = C (ev 1 F) * detC n ^ m := by
  have hT' : ∀ t : TransvectionStruct (Fin n) ℂ, LeftInv F t.toMatrix := fun t A => by
    rw [← ev_leftMul, hT t]
  have hval : ∀ A : Matrix (Fin n) (Fin n) ℂ, A.det ≠ 0 → ev A F = A.det ^ m * ev 1 F := by
    intro A hA
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq A.det hn
    have hμ0 : μ ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at hμ; exact hA hμ.symm
    set A' := μ⁻¹ • A with hA'
    have hdetA' : A'.det = 1 := by
      rw [hA', det_smul, Fintype.card_fin, inv_pow, hμ, inv_mul_cancel₀ hA]
    obtain ⟨L, L', D, hD⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A'
    have hdetD : ∏ k, D k = 1 := by
      have := congrArg Matrix.det hD
      rw [hdetA', det_mul, det_mul, TransvectionStruct.det_toMatrix_prod, TransvectionStruct.det_toMatrix_prod, det_diagonal] at this
      simpa using this.symm
    have hAeq : A = μ • A' := by rw [hA', smul_smul, mul_inv_cancel₀ hμ0, one_smul]
    have hA'ev : ev A' F = ev 1 F := by
      rw [hD, Matrix.mul_assoc, leftInv_list hT' L, ← Matrix.mul_one ((L'.map TransvectionStruct.toMatrix).prod),
        leftInv_diagonal hT' hn D hdetD, leftInv_list hT' L']
    calc ev A F = ev (μ • A') F := by rw [← hAeq]
      _ = μ ^ (n * m) * ev A' F := ev_smul_of_isHomogeneous hF μ A'
      _ = A.det ^ m * ev 1 F := by rw [pow_mul, hμ, hA'ev]
  set P := F - C (ev 1 F) * detC n ^ m with hP
  have hall : ∀ A : Matrix (Fin n) (Fin n) ℂ, ev A (P * detC n) = 0 := by
    intro A
    rw [ev, eval_mul, ← ev, ← ev, ev_detC]
    by_cases hA : A.det = 0
    · rw [hA, mul_zero]
    · rw [hP, ev, eval_sub, eval_mul, eval_C, eval_pow, ← ev, ← ev, ev_detC, hval A hA]; ring
  have hzero : P * detC n = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    exact hall (Matrix.of fun i j => x (i, j))
  have hdet : detC n ≠ 0 := Matrix.det_mvPolynomialX_ne_zero (Fin n) ℂ
  have hP0 : P = 0 := (mul_eq_zero.1 hzero).resolve_right hdet
  rw [hP, sub_eq_zero] at hP0
  exact hP0

end AlonTarsiConstants
