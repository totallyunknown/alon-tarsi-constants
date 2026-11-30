/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiConstants.HaarAverage
import AlonTarsiConstants.CauchyBinet
import AlonTarsiConstants.CoeffAverage

/-!
# The bound `|∑_𝒦 A(𝒦)^2| ≤ ⟨det^r, det^r⟩`

Let `Y` be the generic `n × k` matrix, `Δ_K(Y)` its maximal minor in the columns `K` (`minorZ`), `N` an `n × k`
matrix with entries `0, 1` and all row sums `r`, and for `𝒦 = (K_1, …, K_r)`

  `A(𝒦) = [y^N] ∏_s Δ_(K_s)(Y)`,  `Q(N) = ∑_𝒦 A(𝒦)^2`  (`coeffA`, `Qsum`).

Main result (`abs_Qsum_le`): `|Q(N)| ≤ |⟨det^r, det^r⟩|` for the generic `n × n` matrix.

Proof. Work in polynomials in a second generic matrix `Y'` with coefficients in `ℂ[Y]`.
* By Cauchy-Binet, `det(Y Y'ᵀ)^r = ∑_𝒦 ∏_s Δ_(K_s)(Y) Δ_(K_s)(Y')`, so the coefficient `Π` of `y'^N` is
  `∑_𝒦 A(𝒦) ∏_s Δ_(K_s)(Y)` and `[y^N] Π = Q(N)` (`coeff_Pi`).
* `det(Y Y'ᵀ)^r` is `det(W)^r` under the linear substitution `W_ij ↦ ∑_c y_ic y'_jc` (coefficients in `ℂ[Y]`), so by
  the transpose property of the Fischer pairing `Π = ⟨det^r, Φ⟩` with `Φ = ∏_(j,c) (∑_i y_ic W_ij)^(N_jc)`.
* `[y^N] Π` is an average over points `z` with `|z_ic| = N_ic` of `Π(z) = ⟨det^r, Φ_z⟩` (`coeff_eq_avg`), and
  `|Φ_z(U)| ≤ 1` on `SU(n)` by the inequality of arithmetic and geometric means (`norm_ev_Phi_le`), so
  `|⟨Φ_z, det^r⟩| ≤ ⟨det^r, det^r⟩` (`norm_fis_le`).
-/

namespace AlonTarsiConstants

open Finset MvPolynomial Matrix

variable {n k r : ℕ}

/-- The maximal minor of the generic `n × k` matrix in the columns `K` (in increasing order). -/
noncomputable def minorZ (n k : ℕ) (K : {K : Finset (Fin k) // K.card = n}) : MvPolynomial (Fin n × Fin k) ℤ :=
  ((Matrix.mvPolynomialX (Fin n) (Fin k) ℤ).submatrix id (subsetEmb K)).det

/-- `A(𝒦) = [y^N] ∏_s Δ_(K_s)(Y)`. -/
noncomputable def coeffA (n k r : ℕ) (N : Fin n × Fin k →₀ ℕ) (𝒦 : Fin r → {K : Finset (Fin k) // K.card = n}) :
    ℤ :=
  (∏ s, minorZ n k (𝒦 s)).coeff N

/-- `Q(N) = ∑_𝒦 A(𝒦)^2`. -/
noncomputable def Qsum (n k r : ℕ) (N : Fin n × Fin k →₀ ℕ) : ℤ :=
  ∑ 𝒦 : Fin r → {K : Finset (Fin k) // K.card = n}, coeffA n k r N 𝒦 ^ 2

/-- The coefficient ring `ℂ[Y]`. -/
abbrev YR (n k : ℕ) := MvPolynomial (Fin n × Fin k) ℂ

/-- The ring of polynomials in `Y'` over `ℂ[Y]`. -/
abbrev OR (n k : ℕ) := MvPolynomial (Fin n × Fin k) (YR n k)

/-- `det(Y Y'ᵀ)^r`. -/
noncomputable def Pdet (n k r : ℕ) : OR n k :=
  ((Matrix.of fun i c => (C (X (i, c) : YR n k) : OR n k)) *
    (Matrix.mvPolynomialX (Fin n) (Fin k) (YR n k))ᵀ).det ^ r

/-- `ℤ[Y] → ℂ[Y] → ℂ[Y][Y']`, as constants. -/
noncomputable def psiC (n k : ℕ) : MvPolynomial (Fin n × Fin k) ℤ →+* OR n k :=
  (C : YR n k →+* OR n k).comp (MvPolynomial.map (Int.castRingHom ℂ))

/-- `ℤ[Y'] → ℂ[Y][Y']`. -/
noncomputable def chiC (n k : ℕ) : MvPolynomial (Fin n × Fin k) ℤ →+* OR n k :=
  MvPolynomial.map (algebraMap ℤ (YR n k))

lemma Pdet_eq (n k r : ℕ) : Pdet n k r = ∑ 𝒦 : Fin r → {K : Finset (Fin k) // K.card = n},
    psiC n k (∏ s, minorZ n k (𝒦 s)) * chiC n k (∏ s, minorZ n k (𝒦 s)) := by
  rw [Pdet, det_mul_rect, Fintype.sum_pow]
  refine sum_congr rfl fun 𝒦 _ => ?_
  rw [map_prod, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun s _ => ?_
  rw [minorZ, RingHom.map_det, RingHom.map_det]
  congr 1
  · congr 1; ext i l; simp [psiC, Matrix.mvPolynomialX]
  · rw [show ((Matrix.mvPolynomialX (Fin n) (Fin k) (YR n k))ᵀ.submatrix (subsetEmb (𝒦 s)) id) =
        ((Matrix.mvPolynomialX (Fin n) (Fin k) (YR n k)).submatrix id (subsetEmb (𝒦 s)))ᵀ from rfl, det_transpose]
    congr 1; ext i l; simp [chiC, Matrix.mvPolynomialX]

/-- `[y^N] [y'^N] det(Y Y'ᵀ)^r = Q(N)`. -/
lemma coeff_Pi (n k r : ℕ) (N : Fin n × Fin k →₀ ℕ) :
    ((Pdet n k r).coeff N).coeff N = (Qsum n k r N : ℂ) := by
  rw [Pdet_eq, coeff_sum, coeff_sum, Qsum]
  push_cast
  refine sum_congr rfl fun 𝒦 _ => ?_
  rw [psiC, RingHom.comp_apply, coeff_C_mul, chiC, coeff_map, coeffA]
  rw [show (algebraMap ℤ (YR n k)) ((∏ s, minorZ n k (𝒦 s)).coeff N) =
      C (((∏ s, minorZ n k (𝒦 s)).coeff N : ℤ) : ℂ) by simp, mul_comm, coeff_C_mul, coeff_map]
  simp [sq]

/-! ## The substitution `W_ij ↦ ∑_c y_ic y'_jc` -/

/-- The coefficients of the substitution `W_ij ↦ ∑_c y_ic y'_jc` (coefficients in `ℂ[Y]`). -/
noncomputable def Bsub (n k : ℕ) (v : Fin n × Fin n) (u : Fin n × Fin k) : YR n k :=
  if u.1 = v.2 then X (v.1, u.2) else 0

lemma Pdet_eq_lsubst (n k r : ℕ) :
    Pdet n k r = lsubst (Bsub n k) (MvPolynomial.map (C : ℂ →+* YR n k) (detC n ^ r)) := by
  rw [Pdet, map_pow, map_pow, detC, RingHom.map_det, AlgHom.map_det]
  congr 2
  refine Matrix.ext fun i j => ?_
  simp only [RingHom.mapMatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply,
    map_X, lsubst_X, Matrix.mul_apply, Matrix.of_apply, transpose_apply, Fintype.sum_prod_type, Bsub]
  symm
  rw [sum_eq_single j]
  · simp
  · intro j' _ hj; simp [hj]
  · simp

lemma map_lsubst {σ τ R S : Type*} [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ] [CommRing R] [CommRing S] (φ : R →+* S)
    (D : σ → τ → R) (p : MvPolynomial σ R) :
    MvPolynomial.map φ (lsubst D p) = lsubst (fun v u => φ (D v u)) (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lsubst]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp, lsubst_X, map_sum]

lemma eval_lsubst {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ] (D : σ → τ → ℂ) (x : τ → ℂ) (p : MvPolynomial σ ℂ) :
    eval x (lsubst D p) = eval (fun v => ∑ u, D v u * x u) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lsubst]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp, lsubst_X]

/-- Evaluating the `ℂ[Y]`-coefficients of a Fischer pairing at a point. -/
lemma eval_fis_map_C (z : Fin n × Fin k → ℂ) (q : MatPoly n) (Φ : MvPolynomial (Fin n × Fin n) (YR n k)) :
    eval z (fis (MvPolynomial.map (C : ℂ →+* YR n k) q) Φ) = fis q (MvPolynomial.map (eval z) Φ) := by
  have hs : (MvPolynomial.map (C : ℂ →+* YR n k) q).support ⊆ q.support := fun α hα => by
    rw [mem_support_iff, coeff_map] at hα; rw [mem_support_iff]; intro h; rw [h, map_zero] at hα; exact hα rfl
  rw [fis_eq_sum hs, fis, map_sum]
  refine sum_congr rfl fun α _ => ?_
  simp [coeff_map]

/-- `Φ_z = ∏_(j,c) (∑_i z_ic W_ij)^(N_jc)`. -/
noncomputable def PhiZ (n k : ℕ) (N : Fin n × Fin k →₀ ℕ) (z : Fin n × Fin k → ℂ) : MatPoly n :=
  lsubst (fun (v : Fin n × Fin k) (u : Fin n × Fin n) => if v.1 = u.2 then z (u.1, v.2) else 0)
    (monomial N 1)

/-- `Π(z) = ⟨det^r, Φ_z⟩` for a `0/1` exponent `N`. -/
lemma eval_Pi (N : Fin n × Fin k →₀ ℕ) (hN : ∀ v, N v ≤ 1) (z : Fin n × Fin k → ℂ) :
    eval z ((Pdet n k r).coeff N) = fis (detC n ^ r) (PhiZ n k N z) := by
  have hN1 : mfact N = 1 := by
    rw [mfact]
    exact prod_eq_one fun v _ => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hN v) with h | h <;> simp [h]
  have h1 : (Pdet n k r).coeff N = fis (monomial N 1) (Pdet n k r) := by
    rw [fis_monomial, hN1]; simp
  rw [h1, fis_comm, Pdet_eq_lsubst, fis_lsubst, eval_fis_map_C, map_lsubst, map_monomial, map_one, PhiZ]
  have hfun : (fun (v : Fin n × Fin k) (u : Fin n × Fin n) => eval z (Bsub n k u v)) =
      fun v u => if v.1 = u.2 then z (u.1, v.2) else 0 := by
    funext v u; simp only [Bsub]; split_ifs <;> simp
  rw [hfun]

/-! ## The bound on `SU(n)` -/

lemma ev_PhiZ (N : Fin n × Fin k →₀ ℕ) (z : Fin n × Fin k → ℂ) (U : Matrix (Fin n) (Fin n) ℂ) :
    ev U (PhiZ n k N z) = ∏ v : Fin n × Fin k, (∑ i, z (i, v.2) * U i v.1) ^ N v := by
  rw [ev, PhiZ, eval_lsubst, eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine prod_congr rfl fun v _ => ?_
  congr 1
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single v.1]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

lemma isHomogeneous_PhiZ (N : Fin n × Fin k →₀ ℕ) (z : Fin n × Fin k → ℂ) :
    (PhiZ n k N z).IsHomogeneous N.degree := by
  have h := (isHomogeneous_monomial (1 : ℂ) (rfl : N.degree = N.degree)).aeval
    (fun (v : Fin n × Fin k) => ∑ u : Fin n × Fin n, C (if v.1 = u.2 then z (u.1, v.2) else 0) * X u)
    (fun v => IsHomogeneous.sum _ _ _ fun u _ => isHomogeneous_C_mul_X _ _)
  simpa [PhiZ, lsubst] using h

/-- `|Φ_z(U)| ≤ 1` for `U ∈ SU(n)` when `|z_ic| = N_ic ∈ {0, 1}`. -/
lemma norm_ev_PhiZ_le (N : Fin n × Fin k →₀ ℕ) (hN : ∀ v, N v ≤ 1) (z : Fin n × Fin k → ℂ)
    (hz : ∀ v, ‖z v‖ = if N v = 1 then 1 else 0) (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin n) ℂ) : ‖ev U (PhiZ n k N z)‖ ≤ 1 := by
  rw [ev_PhiZ, norm_prod, Fintype.prod_prod_type, prod_comm]
  refine prod_le_one₀ (fun c _ => prod_nonneg fun _ _ => by positivity) fun c _ => ?_
  set w : Fin n → ℂ := fun j => ∑ i, z (i, c) * U i j
  set T := univ.filter fun j : Fin n => N (j, c) = 1
  have h1 : ∏ j, ‖w j ^ N (j, c)‖ = ∏ j ∈ T, ‖w j‖ := by
    rw [prod_filter]
    refine prod_congr rfl fun j _ => ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hN (j, c)) with h | h <;> simp [h]
  rw [h1]
  have hsum : ∑ j ∈ T, ‖w j‖ ^ 2 ≤ T.card := by
    calc ∑ j ∈ T, ‖w j‖ ^ 2 ≤ ∑ j, ‖w j‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
      _ = ∑ i, ‖z (i, c)‖ ^ 2 :=
          sum_norm_sq_unitary (Matrix.specialUnitaryGroup_le_unitaryGroup hU) (fun i => z (i, c))
      _ = T.card := by
          simp only [hz, T, card_filter]
          push_cast
          exact sum_congr rfl fun i _ => by split_ifs <;> simp
  have hp := prod_le_one_of_sum_le_card T (a := fun j => ‖w j‖ ^ 2) (fun _ _ => by positivity) hsum
  rw [prod_pow] at hp
  exact (pow_le_one_iff_of_nonneg (prod_nonneg fun _ _ => norm_nonneg _) (by norm_num)).1 hp

/-- **`|Q(N)| ≤ |⟨det^r, det^r⟩|`** for an `n × k` matrix `N` with entries `0, 1` and entry sum `n r`. -/
theorem norm_Qsum_le (hn : 0 < n) (N : Fin n × Fin k →₀ ℕ) (hN : ∀ v, N v ≤ 1) (hdeg : N.degree = n * r) :
    ‖(Qsum n k r N : ℂ)‖ ≤ ‖fis (detC n ^ r) (detC n ^ r)‖ := by
  set PI := (Pdet n k r).coeff N
  set m := PI.totalDegree + 2
  have hm : 2 ≤ m := by omega
  have hω := Complex.isPrimitiveRoot_exp m (by omega)
  set ω := Complex.exp (2 * Real.pi * Complex.I / m)
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one (by omega)
  have havg := coeff_eq_avg hω hm PI (by omega) N hN
  rw [coeff_Pi] at havg
  have hterm : ∀ a : Fin n × Fin k → Fin m,
      ‖(∏ v, (ω ^ (a v : ℕ)) ^ ((m - 1) * N v)) * eval (avgPoint N ω a) PI‖ ≤
        ‖fis (detC n ^ r) (detC n ^ r)‖ := fun a => by
    rw [norm_mul, norm_prod]
    simp only [norm_pow, hω1, one_pow, prod_const_one, one_mul]
    rw [eval_Pi N hN, fis_comm]
    refine norm_fis_le hn (hdeg ▸ isHomogeneous_PhiZ N _) fun U hU => norm_ev_PhiZ_le N hN _ ?_ U hU
    intro v
    simp only [avgPoint]
    split_ifs <;> simp [hω1]
  have hmpos : (0 : ℝ) < (m : ℝ) ^ Fintype.card (Fin n × Fin k) := by positivity
  have h2 : ‖(m : ℂ) ^ Fintype.card (Fin n × Fin k) * (Qsum n k r N : ℂ)‖ ≤
      (m : ℝ) ^ Fintype.card (Fin n × Fin k) * ‖fis (detC n ^ r) (detC n ^ r)‖ := by
    rw [havg]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun a _ => hterm a).trans ?_
    rw [sum_const, card_univ, Fintype.card_pi, nsmul_eq_mul]
    simp
  rw [norm_mul, norm_pow, Complex.norm_natCast] at h2
  exact le_of_mul_le_mul_left h2 hmpos

end AlonTarsiConstants
