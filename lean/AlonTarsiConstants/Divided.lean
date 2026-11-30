/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# Divisibility of factorially weighted coefficients

For a polynomial `f` with integer coefficients in variables `σ`, a finite set `S` of variables and an integer `d`,
`Divided S d f` says that `d` divides `(∏_{w ∈ S} N_w!) · [x^N] f` for every exponent `N`. For `S` the set of all
variables this is the divisibility `d ∣ N! [x^N] f` of Theorem 2.4; in the language of divided powers it says that
`f / d` lies in the divided power algebra in the variables of `S`.

This file proves the closure properties used in the proof of Theorem 2.4:
* `Divided.add`, `Divided.sum`, `Divided.C_mul`, `Divided.of_dvd`: linear combinations;
* `Divided.mul`, `Divided.prod`, `Divided.pow`: if `d_1 ∣ ...f` and `d_2 ∣ ...g` then `d_1 d_2 ∣ ...(f g)`, because
  `N_w! = binom(N_w, N'_w) N'_w! N''_w!` for `N = N' + N''`;
* `Divided.X_pow`: `n!` divides the weighted coefficients of `x_w^n` for `w ∈ S`;
* `Divided.aeval`: substituting polynomials `g_v` for the variables of `f` keeps `d`, provided that `n!` divides the
  weighted coefficients of every `g_v^n`. Indeed `f = ∑_M (M! f_M) ∏_v g_v^(M_v) / M_v!`.
-/

namespace AlonTarsiConstants

open Finset MvPolynomial
open scoped Nat

variable {σ : Type*}

/-- `d` divides `(∏_{w ∈ S} N_w!) · [x^N] f` for every exponent `N`. -/
def Divided (S : Finset σ) (d : ℤ) (f : MvPolynomial σ ℤ) : Prop :=
  ∀ N : σ →₀ ℕ, d ∣ (∏ w ∈ S, ((N w)! : ℤ)) * f.coeff N

namespace Divided

variable {S : Finset σ}

lemma one_left (f : MvPolynomial σ ℤ) : Divided S 1 f := fun _ => one_dvd _

lemma zero (d : ℤ) : Divided S d 0 := fun _ => by simp

lemma add {d : ℤ} {f g : MvPolynomial σ ℤ} (hf : Divided S d f) (hg : Divided S d g) : Divided S d (f + g) :=
  fun N => by
    rw [show (f + g).coeff N = f.coeff N + g.coeff N by simp, mul_add]
    exact dvd_add (hf N) (hg N)

lemma sum {ι : Type*} (s : Finset ι) {d : ℤ} {F : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ s, Divided S d (F i)) :
    Divided S d (∑ i ∈ s, F i) :=
  fun N => by rw [coeff_sum, mul_sum]; exact dvd_sum fun i hi => h i hi N

lemma of_dvd {d d' : ℤ} {f : MvPolynomial σ ℤ} (hf : Divided S d f) (h : d' ∣ d) : Divided S d' f :=
  fun N => h.trans (hf N)

lemma C_mul {d : ℤ} {f : MvPolynomial σ ℤ} (hf : Divided S d f) (c : ℤ) : Divided S (c * d) (C c * f) :=
  fun N => by
    rw [coeff_C_mul, mul_left_comm]
    exact mul_dvd_mul_left c (hf N)

/-- A monomial `c x^N₀` with `d ∣ (∏_{w ∈ S} N₀_w!) c`. -/
lemma monomial [DecidableEq σ] {d : ℤ} (N₀ : σ →₀ ℕ) (c : ℤ) (h : d ∣ (∏ w ∈ S, ((N₀ w)! : ℤ)) * c) :
    Divided S d (MvPolynomial.monomial N₀ c) := fun N => by
  rw [coeff_monomial]
  split_ifs with hN
  · rw [← hN]; exact h
  · simp

/-- `n!` divides the weighted coefficients of `x_w^n` for `w ∈ S`. -/
lemma X_pow {w : σ} (hw : w ∈ S) (n : ℕ) : Divided S (n ! : ℤ) (X w ^ n) := by
  classical
  rw [X_pow_eq_monomial]
  refine monomial _ _ (Dvd.dvd.mul_right ?_ _)
  have := dvd_prod_of_mem (fun v => ((Finsupp.single w n v)! : ℤ)) hw
  simpa using this

/-- Products: `d_1 d_2` divides the weighted coefficients of `f g`. -/
lemma mul [DecidableEq σ] {d₁ d₂ : ℤ} {f g : MvPolynomial σ ℤ} (hf : Divided S d₁ f) (hg : Divided S d₂ g) :
    Divided S (d₁ * d₂) (f * g) := fun N => by
  rw [coeff_mul, mul_sum]
  refine dvd_sum fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have hfac : ∀ w, ((N w)! : ℤ) = ((N w).choose (x.1 w) : ℤ) * (x.1 w)! * (x.2 w)! := fun w => by
    have h1 : x.1 w + x.2 w = N w := by rw [← hx]; rfl
    have h2 := Nat.choose_mul_factorial_mul_factorial (n := N w) (k := x.1 w) (by omega)
    rw [show N w - x.1 w = x.2 w by omega] at h2
    exact_mod_cast h2.symm
  have : (∏ w ∈ S, ((N w)! : ℤ)) * (f.coeff x.1 * g.coeff x.2) =
      (∏ w ∈ S, ((N w).choose (x.1 w) : ℤ)) *
        (((∏ w ∈ S, ((x.1 w)! : ℤ)) * f.coeff x.1) * ((∏ w ∈ S, ((x.2 w)! : ℤ)) * g.coeff x.2)) := by
    simp only [hfac, prod_mul_distrib]
    ring
  rw [this]
  exact Dvd.dvd.mul_left (mul_dvd_mul (hf x.1) (hg x.2)) _

lemma prod [DecidableEq σ] {ι : Type*} [DecidableEq ι] (s : Finset ι) {d : ι → ℤ} {F : ι → MvPolynomial σ ℤ}
    (h : ∀ i ∈ s, Divided S (d i) (F i)) : Divided S (∏ i ∈ s, d i) (∏ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact one_left 1
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact mul (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi))

lemma pow [DecidableEq σ] {d : ℤ} {f : MvPolynomial σ ℤ} (hf : Divided S d f) (n : ℕ) :
    Divided S (d ^ n) (f ^ n) := by
  induction n with
  | zero => simpa using one_left (S := S) 1
  | succ n ih => rw [pow_succ, pow_succ]; exact mul ih hf

/-- **Substitution.** If `d ∣ M! [x^M] f` for all `M` (all variables weighted) and `n!` divides the `S`-weighted
coefficients of every `g_v^n`, then `d` divides the `S`-weighted coefficients of `f(g)`. -/
lemma aeval [DecidableEq σ] {τ : Type*} [Fintype τ] [DecidableEq τ] {d : ℤ} {f : MvPolynomial τ ℤ}
    (hf : Divided (univ : Finset τ) d f) (g : τ → MvPolynomial σ ℤ)
    (hg : ∀ v n, Divided S (n ! : ℤ) (g v ^ n)) : Divided S d (MvPolynomial.aeval g f) := by
  rw [f.as_sum, map_sum]
  refine sum _ fun M _ => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  have hp := prod M.support (fun v _ => hg v (M v))
  refine (hp.C_mul (f.coeff M)).of_dvd ?_
  have h1 : (∏ w ∈ (univ : Finset τ), ((M w)! : ℤ)) = ∏ v ∈ M.support, ((M v)! : ℤ) := by
    refine (prod_subset (subset_univ _) fun v _ hv => ?_).symm
    rw [Finsupp.notMem_support_iff.1 hv]; simp
  have := hf M
  rw [h1, mul_comm] at this
  exact this

end Divided

end AlonTarsiConstants
