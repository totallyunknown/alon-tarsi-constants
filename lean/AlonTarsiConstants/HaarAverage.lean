/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiConstants.Cayley
import AlonTarsiConstants.CurveInvariance

/-!
# Averaging over `SU(n)`

`SU(n)` is a compact topological group (`isCompact_specialUnitaryGroup`); let `μ` be its Haar probability measure.
For a polynomial `f` in the entries of an `n × n` matrix, homogeneous of degree `n m`, with `|f(U)| ≤ 1` on
`SU(n)`:

  `|⟨f, det^m⟩| ≤ ⟨det^m, det^m⟩`  (`norm_fis_le`).

Proof: the average `F(W) = ∫ f(g⁻¹ W) dμ(g)` is a polynomial (`avgPoly`, coefficients averaged), invariant under
left multiplication by `SU(n)` (Haar invariance), hence under transvections (`leftMul_transvection_of_SU`), hence
`F = F(1) det^m` (`eq_C_mul_detC_pow`). Since `⟨f(g⁻¹ ·), det^m⟩ = ⟨f, det^m⟩` for `g ∈ SU(n)` (transpose property),
`⟨f, det^m⟩ = ⟨F, det^m⟩ = F(1) ⟨det^m, det^m⟩`, and `|F(1)| ≤ ∫ |f(g⁻¹)| ≤ 1`.
-/

namespace AlonTarsiConstants

open MeasureTheory Finset MvPolynomial Matrix

variable {n : ℕ}

/-- `SU(n)` as a type. -/
abbrev SU (n : ℕ) := ↥(Matrix.specialUnitaryGroup (Fin n) ℂ)

instance : IsTopologicalGroup (SU n) where
  continuous_mul := by
    refine continuous_induced_rng.2 ?_
    exact (continuous_subtype_val.comp continuous_fst).matrix_mul (continuous_subtype_val.comp continuous_snd)
  continuous_inv := by
    refine continuous_induced_rng.2 ?_
    exact continuous_subtype_val.matrix_conjTranspose

lemma isCompact_specialUnitaryGroup :
    IsCompact (Matrix.specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hK.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {A : Matrix (Fin n) (Fin n) ℂ | A * star A = 1} :=
      isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose) continuous_const
    have h2 : IsClosed {A : Matrix (Fin n) (Fin n) ℂ | A.det = 1} :=
      isClosed_eq continuous_id.matrix_det continuous_const
    have : (Matrix.specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) =
        {A | A * star A = 1} ∩ {A | A.det = 1} := by
      ext A
      simp [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    rw [this]; exact h1.inter h2
  · intro A hA
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
    intro i j
    exact entry_norm_bound_of_unitary (Matrix.specialUnitaryGroup_le_unitaryGroup hA) i j

noncomputable instance : CompactSpace (SU n) := isCompact_iff_compactSpace.1 isCompact_specialUnitaryGroup

noncomputable instance : MeasurableSpace (SU n) := borel _

instance : BorelSpace (SU n) := ⟨rfl⟩

/-- The Haar probability measure on `SU(n)`. -/
noncomputable def haarSU (n : ℕ) : Measure (SU n) := Measure.haarMeasure ⊤

instance : IsProbabilityMeasure (haarSU n) := by
  constructor
  have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (SU n)))
  simpa [haarSU] using this

instance : (haarSU n).IsMulLeftInvariant := by unfold haarSU; infer_instance

/-! ## Continuity and homogeneity of `f(g ·)` -/

lemma continuous_coeff_leftMul (f : MatPoly n) (α : Fin n × Fin n →₀ ℕ) :
    Continuous fun A : Matrix (Fin n) (Fin n) ℂ => (leftMul A f).coeff α := by
  classical
  induction f using MvPolynomial.induction_on generalizing α with
  | C a => simp only [leftMul, lsubst, aeval_C, algebraMap_eq]; exact continuous_const
  | add p q hp hq => exact ((hp α).add (hq α)).congr fun A => by simp
  | mul_X p v hp =>
    obtain ⟨i, j⟩ := v
    have : ∀ A : Matrix (Fin n) (Fin n) ℂ, (leftMul A (p * X (i, j))).coeff α =
        ∑ l, A i l * (if (l, j) ∈ α.support then (leftMul A p).coeff (α - Finsupp.single (l, j) 1) else 0) := by
      intro A
      rw [map_mul, leftMul_X, mul_sum, coeff_sum]
      refine sum_congr rfl fun l _ => ?_
      have e : leftMul A p * (C (A i l) * X (l, j)) = C (A i l) * (leftMul A p * X (l, j)) := by ring
      simp only [e, coeff_C_mul, coeff_mul_X']
    simp only [this]
    refine continuous_finsetSum _ fun l _ => ?_
    refine (continuous_id.matrix_elem i l).mul ?_
    split_ifs
    · exact hp _
    · exact continuous_const

lemma isHomogeneous_leftMul {f : MatPoly n} {d : ℕ} (hf : f.IsHomogeneous d) (A : Matrix (Fin n) (Fin n) ℂ) :
    (leftMul A f).IsHomogeneous d := by
  have := hf.aeval (fun v => ∑ u, C (leftMat A v u) * X u)
    (fun v => IsHomogeneous.sum _ _ _ fun u _ => isHomogeneous_C_mul_X _ _)
  simpa [leftMul, lsubst] using this

/-- The exponents of total degree `d`. -/
noncomputable def expDeg (n d : ℕ) : Finset (Fin n × Fin n →₀ ℕ) := Finset.finsuppAntidiag univ d

lemma support_subset_expDeg {P : MatPoly n} {d : ℕ} (hP : P.IsHomogeneous d) : P.support ⊆ expDeg n d := by
  intro α hα
  have := hP (mem_support_iff.1 hα)
  rw [expDeg, mem_finsuppAntidiag]
  refine ⟨?_, subset_univ _⟩
  rw [← this, Finsupp.weight_apply, Finsupp.sum]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  exact (sum_subset (subset_univ _) fun v _ hv => by simpa using hv).symm

lemma eq_sum_expDeg {P : MatPoly n} {d : ℕ} (hP : P.IsHomogeneous d) :
    P = ∑ α ∈ expDeg n d, monomial α (P.coeff α) := by
  conv_lhs => rw [P.as_sum]
  exact sum_subset (support_subset_expDeg hP) fun α _ hα => by rw [notMem_support_iff.1 hα, monomial_zero]

/-! ## The averaged polynomial -/

/-- The coefficient of `x^α` in `f(g⁻¹ ·)`. -/
noncomputable def avgCoeff (f : MatPoly n) (α : Fin n × Fin n →₀ ℕ) (g : SU n) : ℂ :=
  (leftMul ((g⁻¹ : SU n) : Matrix (Fin n) (Fin n) ℂ) f).coeff α

lemma continuous_inv_coe : Continuous fun g : SU n => ((g⁻¹ : SU n) : Matrix (Fin n) (Fin n) ℂ) :=
  continuous_subtype_val.comp continuous_inv

lemma integrable_of_continuous {φ : SU n → ℂ} (hφ : Continuous φ) : Integrable φ (haarSU n) :=
  hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)

lemma integrable_avgCoeff (f : MatPoly n) (α : Fin n × Fin n →₀ ℕ) : Integrable (avgCoeff f α) (haarSU n) :=
  integrable_of_continuous ((continuous_coeff_leftMul f α).comp continuous_inv_coe)

/-- The average `F(W) = ∫ f(g⁻¹ W) dμ(g)` of a polynomial homogeneous of degree `d`. -/
noncomputable def avgPoly (f : MatPoly n) (d : ℕ) : MatPoly n :=
  ∑ α ∈ expDeg n d, monomial α (∫ g, avgCoeff f α g ∂haarSU n)

lemma isHomogeneous_avgPoly (f : MatPoly n) (d : ℕ) : (avgPoly f d).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun α hα => isHomogeneous_monomial _ ?_
  rw [expDeg, mem_finsuppAntidiag] at hα
  rw [Finsupp.degree, ← hα.1]
  exact sum_subset (subset_univ _) fun v _ hv => by simpa using hv

lemma ev_eq_sum_expDeg {P : MatPoly n} {d : ℕ} (hP : P.IsHomogeneous d) (A : Matrix (Fin n) (Fin n) ℂ) :
    ev A P = ∑ α ∈ expDeg n d, P.coeff α * ev A (monomial α 1) := by
  conv_lhs => rw [eq_sum_expDeg hP]
  rw [ev, map_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [ev, eval_monomial, eval_monomial, one_mul]

/-- `F(A) = ∫ f(g⁻¹ A) dμ(g)`. -/
lemma ev_avgPoly {f : MatPoly n} {d : ℕ} (hf : f.IsHomogeneous d) (A : Matrix (Fin n) (Fin n) ℂ) :
    ev A (avgPoly f d) = ∫ g, ev (((g⁻¹ : SU n) : Matrix (Fin n) (Fin n) ℂ) * A) f ∂haarSU n := by
  rw [ev_eq_sum_expDeg (isHomogeneous_avgPoly f d)]
  have h1 : ∀ g : SU n, ev (((g⁻¹ : SU n) : Matrix (Fin n) (Fin n) ℂ) * A) f =
      ∑ α ∈ expDeg n d, avgCoeff f α g * ev A (monomial α 1) := fun g => by
    rw [← ev_leftMul, ev_eq_sum_expDeg (isHomogeneous_leftMul hf _)]; rfl
  simp only [h1]
  rw [integral_finsetSum _ fun α _ => (integrable_avgCoeff f α).mul_const _]
  refine sum_congr rfl fun α _ => ?_
  rw [integral_mul_const]
  congr 1
  rw [avgPoly, coeff_sum]
  rw [sum_eq_single α]
  · simp
  · intro β _ hβ; simp [coeff_monomial, hβ]
  · intro h; exact absurd ‹α ∈ expDeg n d› h

/-- `⟨F, q⟩ = ∫ ⟨f(g⁻¹ ·), q⟩ dμ(g)`. -/
lemma fis_avgPoly {f : MatPoly n} {d : ℕ} (hf : f.IsHomogeneous d) (q : MatPoly n) :
    fis (avgPoly f d) q = ∫ g, fis (leftMul ((g⁻¹ : SU n) : Matrix (Fin n) (Fin n) ℂ) f) q ∂haarSU n := by
  have h1 : ∀ g : SU n, fis (leftMul ((g⁻¹ : SU n) : Matrix (Fin n) (Fin n) ℂ) f) q =
      ∑ α ∈ expDeg n d, (mfact α : ℂ) * avgCoeff f α g * q.coeff α := fun g =>
    fis_eq_sum (support_subset_expDeg (isHomogeneous_leftMul hf _)) q
  simp only [h1]
  rw [integral_finsetSum _ fun α _ => ((integrable_avgCoeff f α).const_mul _).mul_const _, avgPoly, fis_sum_left]
  refine sum_congr rfl fun α _ => ?_
  rw [fis_monomial, integral_mul_const, integral_const_mul]

/-- `F` is invariant under left multiplication by `SU(n)`. -/
lemma avgPoly_invariant {f : MatPoly n} {d : ℕ} (hf : f.IsHomogeneous d) :
    ∀ h ∈ Matrix.specialUnitaryGroup (Fin n) ℂ, ∀ A, ev (h * A) (avgPoly f d) = ev A (avgPoly f d) := by
  intro h hh A
  rw [ev_avgPoly hf, ev_avgPoly hf]
  set h' : SU n := ⟨h, hh⟩
  have : ∀ g : SU n, ev (((g⁻¹ : SU n) : Matrix (Fin n) (Fin n) ℂ) * (h * A)) f =
      (fun g : SU n => ev (((g⁻¹ : SU n) : Matrix (Fin n) (Fin n) ℂ) * A) f) (h'⁻¹ * g) := fun g => by
    have e : (((h'⁻¹ * g)⁻¹ : SU n) : Matrix (Fin n) (Fin n) ℂ) = ((g⁻¹ : SU n) : Matrix (Fin n) (Fin n) ℂ) * h := by
      rw [_root_.mul_inv_rev, inv_inv]; rfl
    simp only [e, Matrix.mul_assoc]
  simp only [this]
  exact integral_mul_left_eq_self (fun g : SU n => ev (((g⁻¹ : SU n) : Matrix (Fin n) (Fin n) ℂ) * A) f) h'⁻¹

/-! ## The bound -/

lemma fis_leftMul_left (B : Matrix (Fin n) (Fin n) ℂ) (p q : MatPoly n) :
    fis (leftMul B p) q = fis p (leftMul Bᵀ q) := by
  rw [fis_leftMul, transpose_transpose]

/-- `⟨f, det^m⟩ = F(1) ⟨det^m, det^m⟩` for the average `F` of `f`. -/
theorem fis_eq_avg_mul (hn : 0 < n) {m : ℕ} {f : MatPoly n} (hf : f.IsHomogeneous (n * m)) :
    fis f (detC n ^ m) = ev 1 (avgPoly f (n * m)) * fis (detC n ^ m) (detC n ^ m) := by
  have hcov : ∀ g : SU n, fis (leftMul ((g⁻¹ : SU n) : Matrix (Fin n) (Fin n) ℂ) f) (detC n ^ m) =
      fis f (detC n ^ m) := fun g => by
    have hdet : ((g⁻¹ : SU n) : Matrix (Fin n) (Fin n) ℂ).det = 1 :=
      (Matrix.mem_specialUnitaryGroup_iff.1 (g⁻¹).2).2
    rw [fis_leftMul_left, leftMul_detC_pow, det_transpose, hdet, one_pow, C_1, one_mul]
  have h1 : fis f (detC n ^ m) = fis (avgPoly f (n * m)) (detC n ^ m) := by
    rw [fis_avgPoly hf]
    simp only [hcov]
    rw [integral_const, probReal_univ, one_smul]
  have hT := fun t => leftMul_transvection_of_SU (isHomogeneous_avgPoly f (n * m)) (avgPoly_invariant hf) t
  have hF := eq_C_mul_detC_pow hn (isHomogeneous_avgPoly f (n * m)) hT
  rw [h1]
  conv_lhs => rw [hF]
  rw [fis_C_mul_left]

/-- **Averaging bound.** If `f` is homogeneous of degree `n m` and `|f(U)| ≤ 1` on `SU(n)`, then
`|⟨f, det^m⟩| ≤ |⟨det^m, det^m⟩|`. -/
theorem norm_fis_le (hn : 0 < n) {m : ℕ} {f : MatPoly n} (hf : f.IsHomogeneous (n * m))
    (hbound : ∀ U ∈ Matrix.specialUnitaryGroup (Fin n) ℂ, ‖ev U f‖ ≤ 1) :
    ‖fis f (detC n ^ m)‖ ≤ ‖fis (detC n ^ m) (detC n ^ m)‖ := by
  rw [fis_eq_avg_mul hn hf, norm_mul]
  have hc : ‖ev 1 (avgPoly f (n * m))‖ ≤ 1 := by
    rw [ev_avgPoly hf]
    have := norm_integral_le_of_norm_le_const (μ := haarSU n)
      (f := fun g : SU n => ev (((g⁻¹ : SU n) : Matrix (Fin n) (Fin n) ℂ) * 1) f) (C := 1)
      (Filter.Eventually.of_forall fun g => by
        rw [Matrix.mul_one]; exact hbound _ (g⁻¹).2)
    rwa [probReal_univ, mul_one] at this
  calc ‖ev 1 (avgPoly f (n * m))‖ * ‖fis (detC n ^ m) (detC n ^ m)‖
      ≤ 1 * ‖fis (detC n ^ m) (detC n ^ m)‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ = _ := one_mul _

end AlonTarsiConstants
