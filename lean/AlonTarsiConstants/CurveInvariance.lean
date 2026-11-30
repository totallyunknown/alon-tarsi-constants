/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiConstants.Invariance

/-!
# From invariance under `SU(n)` to invariance under transvections

Let `F` be a homogeneous polynomial in the entries of an `n × n` matrix with `F(g W) = F(W)` for all `g` in the
special unitary group. Then `F(T W) = F(W)` for every transvection `T` (`leftMul_transvection_of_SU`).

Proof (an algebraic substitute for the Zariski density of `SU(n)` in `SL_n(ℂ)`):
* For `i ≠ j` the rotations `R_1 = (c, -s; s, c)` and `R_2 = (c, i s; i s, c)` in the coordinates `i, j`
  (`blk`), with `c = (1-u²)/(1+u²)`, `s = 2u/(1+u²)` and real `u`, lie in `SU(n)`. Hence the polynomial
  `u ↦ F(N(u) W)`, `N(u) = (1+u²) R(u)`, equals `(1+u²)^d F(W)` for infinitely many `u`, so identically, and its
  derivative at `0` vanishes. By the chain rule (`derivative_aeval`) this derivative is `D_E F(W)` with
  `D_E F(W) = ∑_(p,q) (E W)_pq ∂_pq F(W)` (`dop`) and `E = 2(E_ji - E_ij)`, resp. `E = 2i(E_ij + E_ji)`.
* `D_E F` is linear in `E` and `E_ij = (-(E_ji - E_ij)) / 2 - i · i(E_ij + E_ji) / 2`, so `D_(E_ij) F = 0`.
* Along `t ↦ (1 + t E_ij) W` the derivative of `F` is `D_(E_ij) F((1 + t E_ij) W) = 0`, because `E_ij^2 = 0`;
  hence `F((1 + t E_ij) W) = F(W)`.
-/

namespace AlonTarsiConstants

open Finset MvPolynomial Matrix Polynomial

variable {n : ℕ}

/-! ## Embedded `2 × 2` blocks -/

/-- The matrix equal to `(a, b; c, d)` in the coordinates `i, j` and to the identity elsewhere. -/
noncomputable def blk (i j : Fin n) (a b c d : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  1 + single i i (a - 1) + single i j b + single j i c + single j j (d - 1)

lemma blk_mul (i j : Fin n) (hij : i ≠ j) (a b c d a' b' c' d' : ℂ) :
    blk i j a b c d * blk i j a' b' c' d' = blk i j (a * a' + b * c') (a * b' + b * d') (c * a' + d * c')
      (c * b' + d * d') := by
  have hji : j ≠ i := Ne.symm hij
  simp only [blk, add_mul, mul_add, one_mul, mul_one, single_mul_single_same]
  ext k l
  simp only [Matrix.add_apply, single_apply, one_apply]
  split_ifs <;> simp_all <;> ring

lemma blk_one (i j : Fin n) : blk i j 1 0 0 1 = 1 := by simp [blk]

lemma star_blk (i j : Fin n) (_hij : i ≠ j) (a b c d : ℂ) :
    star (blk i j a b c d) = blk i j (star a) (star c) (star b) (star d) := by
  simp only [blk, star_add, star_one]
  simp only [star_eq_conjTranspose, conjTranspose_single]
  simp only [star_sub, star_one]
  abel

lemma transvection_eq_blk (i j : Fin n) (x : ℂ) : transvection i j x = blk i j 1 x 0 1 := by
  simp [blk, transvection]

lemma transvection_eq_blk' (i j : Fin n) (x : ℂ) : transvection j i x = blk i j 1 0 x 1 := by
  simp [blk, transvection]

lemma diagonal_eq_blk (i j : Fin n) (hij : i ≠ j) (a d : ℂ) :
    diagonal (Function.update (Function.update (1 : Fin n → ℂ) i a) j d) = blk i j a 0 0 d := by
  have hf : Function.update (Function.update (1 : Fin n → ℂ) i a) j d =
      1 + Pi.single i (a - 1) + Pi.single j (d - 1) := by
    funext x
    simp only [Function.update_apply, Pi.add_apply, Pi.one_apply, Pi.single_apply]
    by_cases hx : x = j
    · subst hx; simp [Ne.symm hij]
    · by_cases hx' : x = i
      · subst hx'; simp [hij]
      · simp [hx, hx']
  rw [hf, show diagonal (1 + Pi.single i (a - 1) + Pi.single j (d - 1)) =
      diagonal 1 + diagonal (Pi.single i (a - 1)) + diagonal (Pi.single j (d - 1)) from by
        rw [diagonal_add, diagonal_add]; rfl, show diagonal (1 : Fin n → ℂ) = 1 from diagonal_one, diagonal_single,
      diagonal_single]
  simp [blk]

lemma det_blk (i j : Fin n) (hij : i ≠ j) (a b c d : ℂ) (ha : a ≠ 0) (he : a * d - b * c ≠ 0) :
    (blk i j a b c d).det = a * d - b * c := by
  set e := (a * d - b * c) / a
  have he' : e ≠ 0 := div_ne_zero he ha
  have h1 : blk i j a b c d = blk i j 1 0 (c / a) 1 * (blk i j 1 (b / e) 0 1 * blk i j a 0 0 e) := by
    rw [blk_mul i j hij, blk_mul i j hij]
    have he2 : d * a - c * b ≠ 0 := by intro h; apply he; linear_combination h
    congr 1 <;> simp only [e] <;> field_simp <;> ring
  rw [h1, det_mul, det_mul, ← transvection_eq_blk', ← transvection_eq_blk, det_transvection_of_ne _ _ (Ne.symm hij),
    det_transvection_of_ne _ _ hij, ← diagonal_eq_blk i j hij, det_diagonal]
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase _ _ (mem_erase.2 ⟨Ne.symm hij, mem_univ j⟩)]
  rw [prod_eq_one fun k hk => by
    simp [(ne_of_mem_erase hk), ne_of_mem_erase (mem_of_mem_erase hk)]]
  simp [hij, e]
  field_simp

/-! ## Polynomial curves and their derivatives -/

/-- `D_E F (A) = ∑_(p,q) (E A)_pq ∂_pq F (A)`. -/
noncomputable def dop (F : MatPoly n) (A E : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ w : Fin n × Fin n, ev A (pderiv w F) * (E * A) w.1 w.2

lemma dop_add (F : MatPoly n) (A E E' : Matrix (Fin n) (Fin n) ℂ) : dop F A (E + E') = dop F A E + dop F A E' := by
  simp only [dop, Matrix.add_mul, Matrix.add_apply, mul_add, sum_add_distrib]

lemma dop_smul (F : MatPoly n) (A E : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) : dop F A (c • E) = c * dop F A E := by
  simp only [dop, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun w _ => by ring

/-- The polynomial `u ↦ F(N(u) A)` for a matrix `N` of polynomials. -/
noncomputable def curvePoly (F : MatPoly n) (N : Matrix (Fin n) (Fin n) ℂ[X]) (A : Matrix (Fin n) (Fin n) ℂ) :
    ℂ[X] :=
  MvPolynomial.aeval (fun w : Fin n × Fin n => (N * A.map Polynomial.C) w.1 w.2) F

lemma eval_aeval_poly {σ : Type*} (g : σ → ℂ[X]) (F : MvPolynomial σ ℂ) (u : ℂ) :
    (MvPolynomial.aeval g F).eval u = MvPolynomial.eval (fun w => (g w).eval u) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp]

lemma eval_curvePoly (F : MatPoly n) (N : Matrix (Fin n) (Fin n) ℂ[X]) (A : Matrix (Fin n) (Fin n) ℂ) (u : ℂ) :
    (curvePoly F N A).eval u = ev (N.map (Polynomial.eval u) * A) F := by
  rw [curvePoly, eval_aeval_poly, ev]
  refine congrArg (fun f => MvPolynomial.eval f F) (funext fun w => ?_)
  simp only [Matrix.mul_apply, Matrix.map_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C]

/-- Chain rule for a polynomial curve. -/
lemma derivative_aeval {σ : Type*} [Fintype σ] [DecidableEq σ] (g : σ → ℂ[X]) (F : MvPolynomial σ ℂ) :
    derivative (MvPolynomial.aeval g F) = ∑ w, MvPolynomial.aeval g (pderiv w F) * derivative (g w) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, sum_add_distrib]
  | mul_X p v hp =>
    have h2 : ∀ w, MvPolynomial.aeval g (pderiv w (p * X v)) =
        MvPolynomial.aeval g (pderiv w p) * g v + if w = v then MvPolynomial.aeval g p else 0 := fun w => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X, map_add, map_mul, map_mul, MvPolynomial.aeval_X]
      by_cases hw : w = v
      · subst hw; simp; ring
      · simp [Ne.symm hw, hw]; ring
    rw [map_mul, derivative_mul, hp, MvPolynomial.aeval_X]
    simp only [h2, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [sum_mul]
    exact congrArg₂ (· + ·) (sum_congr rfl fun w _ => by ring) rfl

lemma eval_derivative_curvePoly (F : MatPoly n) (N : Matrix (Fin n) (Fin n) ℂ[X]) (A : Matrix (Fin n) (Fin n) ℂ)
    (u : ℂ) : (derivative (curvePoly F N A)).eval u = ∑ w : Fin n × Fin n,
      ev (N.map (Polynomial.eval u) * A) (pderiv w F) * ((N.map fun p => (derivative p).eval u) * A) w.1 w.2 := by
  rw [curvePoly, derivative_aeval, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun w _ => ?_
  rw [Polynomial.eval_mul, eval_aeval_poly, ev]
  congr 1
  · refine congrArg (fun f => MvPolynomial.eval f (pderiv w F)) (funext fun v => ?_)
    simp only [Matrix.mul_apply, Matrix.map_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C]
  · simp only [Matrix.mul_apply, Matrix.map_apply, derivative_sum, derivative_mul, derivative_C, mul_zero,
      add_zero, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]

/-- If `F(N(u) A) = (1+u²)^d F(A)` for infinitely many `u` and `N(0) = 1`, then `D_(N'(0)) F (A) = 0`. -/
lemma dop_eq_zero_of_curve (F : MatPoly n) (A : Matrix (Fin n) (Fin n) ℂ) (N : Matrix (Fin n) (Fin n) ℂ[X])
    (d : ℕ) (hN0 : N.map (Polynomial.eval 0) = 1) (S : Set ℂ) (hS : S.Infinite)
    (hval : ∀ u ∈ S, ev (N.map (Polynomial.eval u) * A) F = (1 + u ^ 2) ^ d * ev A F) :
    dop F A (N.map fun p => (derivative p).eval 0) = 0 := by
  have h1 : curvePoly F N A = Polynomial.C (ev A F) * (1 + Polynomial.X ^ 2) ^ d := by
    apply sub_eq_zero.1
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hS.mono fun u hu => ?_
    simp only [Set.mem_ofPred_eq, IsRoot, Polynomial.eval_sub, eval_curvePoly, hval u hu, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
    ring
  have h2 := congrArg (fun p => (derivative p).eval 0) h1
  rw [eval_derivative_curvePoly, hN0, Matrix.one_mul] at h2
  rw [dop, h2]
  simp [derivative_mul, derivative_pow]

/-! ## Rotations in `SU(n)` -/

/-- The polynomial curve `(1+u²) blk(c, p s, q s, c)`, `c = (1-u²)/(1+u²)`, `s = 2u/(1+u²)`. -/
noncomputable def rotCurve (i j : Fin n) (p q : ℂ) : Matrix (Fin n) (Fin n) ℂ[X] :=
  diagonal (fun _ => 1 + Polynomial.X ^ 2) + single i i (-2 * Polynomial.X ^ 2) +
    single i j (Polynomial.C p * 2 * Polynomial.X) + single j i (Polynomial.C q * 2 * Polynomial.X) +
      single j j (-2 * Polynomial.X ^ 2)

lemma rotCurve_eval (i j : Fin n) (hij : i ≠ j) (p q u : ℂ) (hu : 1 + u ^ 2 ≠ 0) :
    (rotCurve i j p q).map (Polynomial.eval u) = (1 + u ^ 2) •
      blk i j ((1 - u ^ 2) / (1 + u ^ 2)) (p * (2 * u / (1 + u ^ 2))) (q * (2 * u / (1 + u ^ 2)))
        ((1 - u ^ 2) / (1 + u ^ 2)) := by
  have hji : j ≠ i := Ne.symm hij
  ext k l
  simp only [rotCurve, blk, Matrix.map_apply, Matrix.add_apply, diagonal_apply, single_apply, one_apply,
    Matrix.smul_apply, smul_eq_mul]
  by_cases h1 : i = k <;> by_cases h2 : j = k <;> by_cases h3 : i = l <;> by_cases h4 : j = l <;>
    by_cases h5 : k = l <;> subst_vars <;> simp_all <;> field_simp <;> ring

lemma rotCurve_eval_zero (i j : Fin n) (hij : i ≠ j) (p q : ℂ) : (rotCurve i j p q).map (Polynomial.eval 0) = 1 := by
  rw [rotCurve_eval i j hij p q 0 (by norm_num)]
  simp [blk]

lemma rotCurve_derivative (i j : Fin n) (p q : ℂ) :
    (rotCurve i j p q).map (fun r => (derivative r).eval 0) = single i j (2 * p) + single j i (2 * q) := by
  ext k l
  simp only [rotCurve, Matrix.map_apply, Matrix.add_apply, diagonal_apply, single_apply]
  split_ifs <;> simp <;> ring

/-- The rotation `blk(c, p s, q s, c)` with real `c, s`, `c² + s² = 1`, `p = -conj q`, `|q| = 1` is in `SU(n)`. -/
lemma blk_mem_SU (i j : Fin n) (hij : i ≠ j) (p q : ℂ) (hpq : p = -star q) (hq : star q * q = 1) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) (hc : c ≠ 0) :
    blk i j c (p * s) (q * s) c ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, star_blk i j hij, blk_mul i j hij]
  have hcs' : ((c : ℂ)) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hstar : ∀ x : ℝ, star (x : ℂ) = x := fun x => Complex.conj_ofReal x
  simp only [star_mul', hstar]
  subst hpq
  simp only [star_neg, star_star]
  constructor
  · rw [← blk_one i j]
    congr 1
    · linear_combination hcs' + (s : ℂ) ^ 2 * hq
    · ring
    · ring
    · linear_combination hcs' + (s : ℂ) ^ 2 * hq
  · rw [det_blk i j hij _ _ _ _ (by exact_mod_cast hc) (by
      rw [show (c : ℂ) * c - -star q * s * (q * s) = 1 by linear_combination hcs' + (s : ℂ) ^ 2 * hq]
      exact one_ne_zero)]
    linear_combination hcs' + (s : ℂ) ^ 2 * hq

/-! ## The main statement -/

variable {F : MatPoly n} {d : ℕ}

lemma dop_rot (hF : F.IsHomogeneous d)
    (hSU : ∀ g ∈ Matrix.specialUnitaryGroup (Fin n) ℂ, ∀ A, ev (g * A) F = ev A F)
    (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) (hij : i ≠ j) (p q : ℂ) (hpq : p = -star q) (hq : star q * q = 1) :
    dop F A (single i j (2 * p) + single j i (2 * q)) = 0 := by
  rw [← rotCurve_derivative i j p q]
  set S : Set ℂ := (fun t : ℝ => (t : ℂ)) '' {t : ℝ | t ^ 2 ≠ 1}
  have hS : S.Infinite := by
    refine Set.Infinite.image (fun a _ b _ h => Complex.ofReal_injective h) ?_
    have hfin : ({t : ℝ | t ^ 2 = 1} : Set ℝ).Finite := by
      refine Set.Finite.subset (s := {1, -1}) (by simp) fun t ht => ?_
      simp only [Set.mem_ofPred_eq] at ht
      have : (t - 1) * (t + 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.1 this with h | h
      · simp [show t = 1 by linarith]
      · simp [show t = -1 by linarith]
    exact hfin.infinite_compl
  refine dop_eq_zero_of_curve F A _ d (rotCurve_eval_zero i j hij p q) S hS ?_
  rintro u ⟨t, ht, rfl⟩
  have ht' : t ^ 2 ≠ 1 := ht
  have hpos : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  have hu : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hpos
  rw [rotCurve_eval i j hij p q _ hu, Matrix.smul_mul, ev_smul_of_isHomogeneous hF]
  set c : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
  set s : ℝ := 2 * t / (1 + t ^ 2)
  have hcs : c ^ 2 + s ^ 2 = 1 := by simp only [c, s]; field_simp; ring
  have hc : c ≠ 0 := by
    simp only [c]; refine div_ne_zero ?_ hpos; intro h; apply ht'; linarith
  have hmem := blk_mem_SU i j hij p q hpq hq c s hcs hc
  have e1 : ((1 - (t : ℂ) ^ 2) / (1 + (t : ℂ) ^ 2)) = (c : ℂ) := by simp only [c]; push_cast; ring
  have e2 : (2 * (t : ℂ) / (1 + (t : ℂ) ^ 2)) = (s : ℂ) := by simp only [s]; push_cast; ring
  rw [e1, e2, hSU _ hmem A]

/-- `D_(E_ij) F = 0`. -/
lemma dop_single (hF : F.IsHomogeneous d)
    (hSU : ∀ g ∈ Matrix.specialUnitaryGroup (Fin n) ℂ, ∀ A, ev (g * A) F = ev A F)
    (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) (hij : i ≠ j) : dop F A (single i j 1) = 0 := by
  have h1 := dop_rot hF hSU A i j hij (-1) 1 (by simp) (by simp)
  have h2 := dop_rot hF hSU A i j hij Complex.I Complex.I (by simp) (by simp)
  have he : single i j (1 : ℂ) = (-1 / 4 : ℂ) • (single i j (2 * -1) + single j i (2 * 1)) +
      (-Complex.I / 4) • (single i j (2 * Complex.I) + single j i (2 * Complex.I)) := by
    ext k l
    simp only [Matrix.add_apply, Matrix.smul_apply, single_apply, smul_eq_mul]
    have hji : j ≠ i := Ne.symm hij
    split_ifs <;> simp_all <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [he, dop_add, dop_smul, dop_smul, h1, h2, mul_zero, mul_zero, add_zero]

/-- **From `SU(n)` to transvections.** A homogeneous polynomial invariant under left multiplication by `SU(n)`
is invariant under left multiplication by transvections. -/
theorem leftMul_transvection_of_SU (hF : F.IsHomogeneous d)
    (hSU : ∀ g ∈ Matrix.specialUnitaryGroup (Fin n) ℂ, ∀ A, ev (g * A) F = ev A F)
    (tv : TransvectionStruct (Fin n) ℂ) : leftMul tv.toMatrix F = F := by
  obtain ⟨i, j, hij, c⟩ := tv
  have hval : ∀ A : Matrix (Fin n) (Fin n) ℂ, ev (transvection i j c * A) F = ev A F := by
    intro A
    set N : Matrix (Fin n) (Fin n) ℂ[X] := 1 + single i j Polynomial.X
    have hNt : ∀ t : ℂ, N.map (Polynomial.eval t) = transvection i j t := fun t => by
      ext k l; simp only [N, transvection, Matrix.map_apply, Matrix.add_apply, single_apply, one_apply]
      split_ifs <;> simp
    have hN' : ∀ t : ℂ, N.map (fun r => (derivative r).eval t) = single i j 1 := fun t => by
      ext k l; simp only [N, Matrix.map_apply, Matrix.add_apply, single_apply, one_apply]
      split_ifs <;> simp
    have hder : derivative (curvePoly F N A) = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.infinite_univ.mono fun t _ => ?_
      simp only [Set.mem_ofPred_eq, IsRoot]
      rw [eval_derivative_curvePoly, hNt, hN']
      have hE : single i j (1 : ℂ) * transvection i j t = single i j 1 := by
        rw [transvection, Matrix.mul_add, Matrix.mul_one, single_mul_single_of_ne (h := Ne.symm hij), add_zero]
      have := dop_single hF hSU (transvection i j t * A) i j hij
      rw [dop, ← Matrix.mul_assoc, hE] at this
      exact this
    have hconst : curvePoly F N A = Polynomial.C ((curvePoly F N A).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.1 hder)
    have h1 := congrArg (Polynomial.eval c) hconst
    have h0 := congrArg (Polynomial.eval 0) hconst
    rw [Polynomial.eval_C, eval_curvePoly, hNt] at h1 h0
    rw [h1, ← h0, show transvection i j (0 : ℂ) = 1 by simp [transvection], Matrix.one_mul]
  apply MvPolynomial.funext
  intro x
  exact (ev_leftMul _ (Matrix.of fun a b => x (a, b)) F).trans (hval _)

end AlonTarsiConstants
