/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiConstants.DetCoeff
import AlonTarsiConstants.Fischer

/-!
# A coefficient count for Cayley's identity

With `Δ = (s - 1) I` (as an exponent) and `s ≥ 1`,

  `∑_σ sgn σ (Δ + P_σ)! [x^(Δ + P_σ)] det(X)^s = Δ! s (s+1) ⋯ (s+n-1)`  (`cayley_count`),

and `[x^Δ] det(X)^(s-1) = 1` (`coeff_detX_pow_diag`).

By equation (2.1) the left side is a sum over pairs `(σ, τ)` of a permutation and an `s`-tuple of permutations with
`P_τ_1 + ⋯ + P_τ_s = Δ + P_σ`. This equation holds iff the `τ_t` have pairwise disjoint supports and `σ` is their
product; then `sgn σ = ∏ sgn τ_t` and `(Δ + P_σ)! = Δ! s^f`, where `f` is the number of points fixed by all `τ_t`.
So the left side is `Δ! ∑_τ s^f` over the tuples with disjoint supports. Colouring every point with the index of
the permutation that moves it (and fixed points freely) turns `∑_τ s^f` into `∑_c ∏_t |c⁻¹(t)|!` over the maps
`c : Fin n → Fin s`, which satisfies `W(n+1) = (n + s) W(n)`.
-/

namespace AlonTarsiConstants

open Finset Equiv MvPolynomial
open scoped Nat

variable {n : ℕ}

/-- The exponent of `x_11 ⋯ x_nn`. -/
noncomputable def diagExp (n : ℕ) : Fin n × Fin n →₀ ℕ := permExp (1 : Perm (Fin n))

lemma card_fiber_cons {n s : ℕ} (c0 : Fin s) (c' : Fin n → Fin s) (t : Fin s) :
    (univ.filter fun b => (Fin.cons c0 c' : Fin (n + 1) → Fin s) b = t).card =
      (univ.filter fun b => c' b = t).card + if c0 = t then 1 else 0 := by
  rw [card_filter, card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

lemma sum_card_fiber {n s : ℕ} (c : Fin n → Fin s) : ∑ t, (univ.filter fun b => c b = t).card = n := by
  rw [← card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ) (fun _ _ => mem_univ _)]
  simp

/-- `∑_c ∏_t |c⁻¹(t)|! = s (s+1) ⋯ (s+n-1)`. -/
theorem sum_prod_fiber_factorial (s : ℕ) : ∀ n : ℕ,
    ∑ c : Fin n → Fin s, ∏ t, ((univ.filter fun b => c b = t).card)! = ∏ i ∈ range n, (s + i)
  | 0 => by simp
  | n + 1 => by
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Fin s) (fun p => ∏ t, ((univ.filter fun b =>
      (Fin.cons p.1 p.2 : Fin (n + 1) → Fin s) b = t).card)!) _ (fun p => rfl), Fintype.sum_prod_type, sum_comm,
      prod_range_succ, ← sum_prod_fiber_factorial s n, sum_mul]
    refine sum_congr rfl fun c' _ => ?_
    simp only [card_fiber_cons]
    have h1 : ∀ c0 : Fin s, ∏ t, ((univ.filter fun b => c' b = t).card + if c0 = t then 1 else 0)! =
        (∏ t, ((univ.filter fun b => c' b = t).card)!) * ((univ.filter fun b => c' b = c0).card + 1) := by
      intro c0
      rw [← mul_prod_erase univ _ (mem_univ c0), ← mul_prod_erase univ (fun t => ((univ.filter fun b => c' b = t).card)!) (mem_univ c0)]
      rw [prod_congr rfl fun t ht => by rw [ite_eq_right (Ne.symm (ne_of_mem_erase ht)), add_zero]]
      rw [ite_eq_left (rfl : _ = _), Nat.factorial_succ]
      ring
    simp only [h1, ← mul_sum]
    congr 1
    rw [sum_add_distrib, sum_card_fiber, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    ring


/-! ## Tuples of permutations with disjoint supports -/

variable {s : ℕ}

/-- The permutations `τ_t` have pairwise disjoint supports. -/
def Disj (τ : Fin s → Perm (Fin n)) : Prop := ∀ b t t', τ t b ≠ b → τ t' b ≠ b → t = t'

/-- A colouring `c` compatible with `τ`: every moved point gets the index of the permutation moving it. -/
def Compat (τ : Fin s → Perm (Fin n)) (c : Fin n → Fin s) : Prop := ∀ b t, τ t b ≠ b → c b = t

/-- The number of points fixed by all `τ_t`. -/
def cfix (τ : Fin s → Perm (Fin n)) : ℕ := (univ.filter fun b => ∀ t, τ t b = b).card

instance (τ : Fin s → Perm (Fin n)) : Decidable (Disj τ) := by unfold Disj; infer_instance
instance (τ : Fin s → Perm (Fin n)) (c : Fin n → Fin s) : Decidable (Compat τ c) := by
  unfold Compat; infer_instance

lemma compat_iff (τ : Fin s → Perm (Fin n)) (c : Fin n → Fin s) :
    Compat τ c ↔ ∀ t b, c b ≠ t → τ t b = b :=
  ⟨fun h t b hb => by_contra fun h' => hb (h b t h'), fun h b t hb => by_contra fun h' => hb (h t b h')⟩

lemma disj_of_compat {τ : Fin s → Perm (Fin n)} {c : Fin n → Fin s} (h : Compat τ c) : Disj τ :=
  fun b t t' ht ht' => (h b t ht).symm.trans (h b t' ht')

/-- The compatible colourings of a tuple with disjoint supports: `s^f`. -/
lemma card_compat (τ : Fin s → Perm (Fin n)) (hD : Disj τ) :
    (univ.filter (Compat τ)).card = s ^ cfix τ := by
  classical
  set A : Fin n → Finset (Fin s) := fun b => univ.filter fun t => ∀ t', τ t' b ≠ b → t' = t
  have hA : univ.filter (Compat τ) = Fintype.piFinset A := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, A, Compat]
    exact ⟨fun h b t' ht' => (h b t' ht').symm, fun h b t ht => (h b t ht).symm⟩
  have hcard : ∀ b, (A b).card = if ∀ t, τ t b = b then s else 1 := fun b => by
    split_ifs with hb
    · have : A b = univ := by
        ext t; simp only [A, mem_filter, mem_univ, true_and, iff_true]
        intro t' ht'; exact absurd (hb t') ht'
      rw [this, card_univ, Fintype.card_fin]
    · simp only [not_forall] at hb
      obtain ⟨t0, ht0⟩ := hb
      have : A b = {t0} := by
        ext t; simp only [A, mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h => (h t0 ht0).symm, fun h t' ht' => h ▸ hD b t' t0 ht' ht0⟩
      rw [this, card_singleton]
  rw [hA, Fintype.card_piFinset, prod_congr rfl fun b _ => hcard b, prod_ite, prod_const, prod_const_one,
    mul_one]
  rfl

/-- The tuples compatible with a colouring `c`: `∏_t |c⁻¹(t)|!`. -/
lemma card_tuples (c : Fin n → Fin s) :
    (univ.filter fun τ : Fin s → Perm (Fin n) => Compat τ c).card =
      ∏ t, ((univ.filter fun b => c b = t).card)! := by
  classical
  have h : (univ.filter fun τ : Fin s → Perm (Fin n) => Compat τ c) =
      Fintype.piFinset fun t => univ.filter fun π : Perm (Fin n) => ∀ b, ¬ c b = t → π b = b := by
    ext τ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, compat_iff]
  rw [h, Fintype.card_piFinset]
  refine prod_congr rfl fun t _ => ?_
  rw [← Fintype.card_subtype, ← Fintype.card_congr (Perm.subtypeEquivSubtypePerm (fun b => c b = t)),
    Fintype.card_perm, Fintype.card_subtype]

/-- `∑_τ s^f = s (s+1) ⋯ (s+n-1)` over the tuples with disjoint supports. -/
theorem sum_disj_pow (n s : ℕ) :
    ∑ τ ∈ univ.filter (fun τ : Fin s → Perm (Fin n) => Disj τ), s ^ cfix τ = ∏ i ∈ range n, (s + i) := by
  classical
  rw [← sum_prod_fiber_factorial s n]
  calc ∑ τ ∈ univ.filter (fun τ : Fin s → Perm (Fin n) => Disj τ), s ^ cfix τ
      = ∑ τ : Fin s → Perm (Fin n), ∑ c : Fin n → Fin s, if Disj τ ∧ Compat τ c then 1 else 0 := by
        rw [sum_filter]
        refine sum_congr rfl fun τ _ => ?_
        split_ifs with hD
        · rw [← card_compat τ hD, card_filter]
          exact sum_congr rfl fun c _ => by simp [hD]
        · simp [hD]
    _ = ∑ c : Fin n → Fin s, ∑ τ : Fin s → Perm (Fin n), if Compat τ c then 1 else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun c _ => sum_congr rfl fun τ _ => ?_
        by_cases h : Compat τ c
        · simp [h, disj_of_compat h]
        · simp [h]
    _ = _ := by
        refine sum_congr rfl fun c _ => ?_
        rw [← card_tuples c, card_filter]

/-! ## The product of a tuple with disjoint supports -/

lemma disj_tail {τ : Fin (s + 1) → Perm (Fin n)} (hD : Disj τ) : Disj (fun i : Fin s => τ i.succ) :=
  fun b _ _ ht ht' => Fin.succ_injective _ (hD b _ _ ht ht')

/-- The product `σ = τ_0 τ_1 ⋯` of a tuple with disjoint supports moves `b` as the `τ_t` moving it. -/
theorem prod_apply_disj : ∀ (s : ℕ) (τ : Fin s → Perm (Fin n)), Disj τ → ∀ b,
    ((∀ t, τ t b = b) → (List.ofFn τ).prod b = b) ∧ (∀ t, τ t b ≠ b → (List.ofFn τ).prod b = τ t b)
  | 0, τ, _, b => ⟨fun _ => by simp, fun t => t.elim0⟩
  | s + 1, τ, hD, b => by
    have ih := prod_apply_disj s (fun i => τ i.succ) (disj_tail hD)
    rw [List.ofFn_succ, List.prod_cons]
    refine ⟨fun h => ?_, fun t ht => ?_⟩
    · rw [Perm.mul_apply, (ih b).1 fun t => h t.succ, h 0]
    · refine Fin.cases (fun ht0 => ?_) (fun t ht => ?_) t ht
      · have : ∀ t' : Fin s, τ t'.succ b = b := fun t' => by
          by_contra h'; exact Fin.succ_ne_zero t' (hD b _ _ h' ht0)
        rw [Perm.mul_apply, (ih b).1 this]
      · rw [Perm.mul_apply, (ih b).2 t ht]
        set b' := τ t.succ b
        by_contra h0
        have hb' : τ t.succ b' ≠ b' := fun h => ht ((τ t.succ).injective h)
        exact Fin.succ_ne_zero t (hD b' _ _ hb' h0)

lemma diagExp_apply (a b : Fin n) : diagExp n (a, b) = if b = a then 1 else 0 := by
  rw [diagExp, permExp_apply]; rfl

/-- For a tuple with disjoint supports, `∑_t P_τ_t = (s-1) I + P_σ` with `σ` the product. -/
lemma sum_permExp_of_disj (hs : 1 ≤ s) (τ : Fin s → Perm (Fin n)) (hD : Disj τ) :
    ∑ t, permExp (τ t) = (s - 1) • diagExp n + permExp ((List.ofFn τ).prod) := by
  ext ⟨a, b⟩
  simp only [Finsupp.finsetSum_apply, permExp_apply, Finsupp.add_apply, Finsupp.smul_apply, diagExp_apply,
    smul_eq_mul]
  by_cases hm : ∃ t0, τ t0 b ≠ b
  · obtain ⟨t0, ht0⟩ := hm
    rw [(prod_apply_disj s τ hD b).2 t0 ht0, ← add_sum_erase univ _ (mem_univ t0)]
    have : ∀ t ∈ univ.erase t0, (if τ t b = a then 1 else 0 : ℕ) = if b = a then 1 else 0 := fun t ht => by
      by_cases h : τ t b = b
      · rw [h]
      · exact absurd (hD b t t0 h ht0) (ne_of_mem_erase ht)
    rw [sum_congr rfl this, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  · simp only [not_exists, not_not] at hm
    rw [(prod_apply_disj s τ hD b).1 hm]
    simp only [hm, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    split_ifs <;> omega

/-- Conversely, `∑_t P_τ_t = (s-1) I + P_σ` forces disjoint supports. -/
lemma disj_of_sum_eq {τ : Fin s → Perm (Fin n)} {σ : Perm (Fin n)}
    (h : ∑ t, permExp (τ t) = (s - 1) • diagExp n + permExp σ) : Disj τ := by
  intro b t t' ht ht'
  by_contra hne
  have := DFunLike.congr_fun h (b, b)
  simp only [Finsupp.finsetSum_apply, permExp_apply, Finsupp.add_apply, Finsupp.smul_apply, diagExp_apply,
    smul_eq_mul, ite_true, mul_one] at this
  rw [← card_filter] at this
  have hsub : univ.filter (fun t => τ t b = b) ⊆ (univ.erase t).erase t' := by
    intro x hx
    rw [mem_filter] at hx
    refine mem_erase.2 ⟨fun h => ht' (h ▸ hx.2), mem_erase.2 ⟨fun h => ht (h ▸ hx.2), mem_univ _⟩⟩
  have hc := card_le_card hsub
  rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hne, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin] at hc
  have h2 : 2 ≤ s := by
    have := card_le_univ ({t, t'} : Finset (Fin s))
    rw [card_pair hne, Fintype.card_fin] at this; exact this
  split_ifs at this <;> omega

lemma permExp_injective {σ σ' : Perm (Fin n)} (h : permExp σ = permExp σ') : σ = σ' := by
  refine Equiv.ext fun b => ?_
  have := DFunLike.congr_fun h (σ b, b)
  simp only [permExp_apply, ite_true] at this
  by_contra h'
  rw [ite_eq_right (Ne.symm h')] at this
  exact one_ne_zero this

lemma mfact_diag_add (hs : 1 ≤ s) (σ : Perm (Fin n)) :
    mfact ((s - 1) • diagExp n + permExp σ) =
      mfact ((s - 1) • diagExp n) * s ^ (univ.filter fun b => σ b = b).card := by
  have hrow : ∀ (M : Fin n × Fin n →₀ ℕ) (g : Fin n → ℕ), (∀ a b, b ≠ a → M (a, b) ≤ 1) →
      (∀ a, M (a, a) = g a) → mfact M = ∏ a, (g a)! := fun M g h1 h2 => by
    rw [mfact, Fintype.prod_prod_type]
    refine prod_congr rfl fun a _ => ?_
    rw [prod_eq_single a]
    · rw [h2]
    · intro b _ hb
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (h1 a b hb) with h | h <;> simp [h]
    · simp
  rw [hrow _ (fun a => s - 1 + if σ a = a then 1 else 0), hrow _ (fun _ => s - 1)]
  · have hfac : ∀ a, (s - 1 + if σ a = a then 1 else 0)! = (s - 1)! * if σ a = a then s else 1 := by
      intro a
      split_ifs
      · rw [Nat.sub_add_cancel hs, ← Nat.mul_factorial_pred (by omega : s ≠ 0)]; ring
      · simp
    rw [prod_congr rfl fun a _ => hfac a, prod_mul_distrib, prod_ite, prod_const, prod_const_one, mul_one,
      prod_const]
  · intro a b hb; simp [diagExp_apply, hb]
  · intro a; simp [diagExp_apply]
  · intro a b hb; simp only [Finsupp.add_apply, Finsupp.smul_apply, diagExp_apply, ite_eq_right hb, smul_eq_mul,
      mul_zero, zero_add, permExp_apply]; split_ifs <;> omega
  · intro a; simp [diagExp_apply, permExp_apply]

/-! ## The two coefficient statements -/

/-- `[x^(m I)] det(X)^m = 1`. -/
theorem coeff_detX_pow_diag (n m : ℕ) : (detX n ^ m).coeff (m • diagExp n) = 1 := by
  classical
  rw [coeff_detX_pow, sum_eq_single (fun _ => (1 : Perm (Fin n)))]
  · rw [ite_eq_left (by simp [diagExp])]; simp [sgn]
  · intro τ _ hτ
    rw [ite_eq_right]
    intro h
    apply hτ
    funext t
    refine Equiv.ext fun b => ?_
    have := DFunLike.congr_fun h (τ t b, b)
    simp only [Finsupp.finsetSum_apply, permExp_apply, Finsupp.smul_apply, diagExp_apply, smul_eq_mul] at this
    by_contra hb
    have hle := single_le_sum (f := fun t' => if τ t' b = τ t b then 1 else 0) (fun _ _ => Nat.zero_le _)
      (mem_univ t)
    simp only [ite_true] at hle
    rw [this, ite_eq_right (fun h => hb h.symm), mul_zero] at hle
    exact absurd hle (by norm_num)
  · simp

/-- **The coefficient count for Cayley's identity.** -/
theorem cayley_count (n s : ℕ) (hs : 1 ≤ s) :
    ∑ σ : Perm (Fin n), sgn σ * (mfact ((s - 1) • diagExp n + permExp σ) : ℤ) *
      (detX n ^ s).coeff ((s - 1) • diagExp n + permExp σ) =
        (mfact ((s - 1) • diagExp n) : ℤ) * ∏ i ∈ range n, ((s + i : ℕ) : ℤ) := by
  classical
  set Δ := (s - 1) • diagExp n
  have hper : ∀ τ : Fin s → Perm (Fin n), (∑ σ : Perm (Fin n),
      (if ∑ t, permExp (τ t) = Δ + permExp σ then sgn σ * (mfact (Δ + permExp σ) : ℤ) * ∏ t, sgn (τ t) else 0)) =
        if Disj τ then (mfact Δ : ℤ) * s ^ cfix τ else 0 := by
    intro τ
    by_cases hD : Disj τ
    · rw [ite_eq_left hD]
      set σ0 := (List.ofFn τ).prod
      have h0 := sum_permExp_of_disj hs τ hD
      rw [sum_eq_single σ0]
      · rw [ite_eq_left h0, mfact_diag_add hs]
        have hsgn : sgn σ0 * ∏ t, sgn (τ t) = 1 := by
          have : sgn σ0 = ∏ t, sgn (τ t) := by
            simp only [sgn, σ0, map_list_prod, List.map_ofFn, List.prod_ofFn, Units.coe_prod]
            rfl
          rw [this, ← prod_mul_distrib]
          exact prod_eq_one fun t _ => by
            rcases Int.units_eq_one_or (Perm.sign (τ t)) with h | h <;> simp [sgn, h]
        have hfix : (univ.filter fun b => σ0 b = b) = univ.filter fun b => ∀ t, τ t b = b := by
          ext b
          simp only [mem_filter, mem_univ, true_and]
          refine ⟨fun h t => by_contra fun ht => ?_, fun h => (prod_apply_disj s τ hD b).1 h⟩
          rw [(prod_apply_disj s τ hD b).2 t ht] at h
          exact ht h
        rw [hfix]
        push_cast
        calc sgn σ0 * ((mfact Δ : ℤ) * (s : ℤ) ^ (univ.filter fun b => ∀ t, τ t b = b).card) * ∏ t, sgn (τ t)
            = (sgn σ0 * ∏ t, sgn (τ t)) * ((mfact Δ : ℤ) * (s : ℤ) ^ cfix τ) := by rw [cfix]; ring
          _ = _ := by rw [hsgn, one_mul]
      · intro σ _ hσ
        rw [ite_eq_right]
        intro h
        exact hσ (permExp_injective (add_left_cancel (h.symm.trans h0)))
      · simp
    · rw [ite_eq_right hD]
      exact sum_eq_zero fun σ _ => ite_eq_right fun h => absurd (disj_of_sum_eq h) hD
  calc ∑ σ : Perm (Fin n), sgn σ * (mfact (Δ + permExp σ) : ℤ) * (detX n ^ s).coeff (Δ + permExp σ)
      = ∑ τ : Fin s → Perm (Fin n), ∑ σ : Perm (Fin n),
          (if ∑ t, permExp (τ t) = Δ + permExp σ then sgn σ * (mfact (Δ + permExp σ) : ℤ) * ∏ t, sgn (τ t)
            else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun σ _ => ?_
        rw [coeff_detX_pow, mul_sum]
        refine sum_congr rfl fun τ _ => ?_
        split_ifs <;> ring
    _ = ∑ τ : Fin s → Perm (Fin n), if Disj τ then (mfact Δ : ℤ) * s ^ cfix τ else 0 :=
        sum_congr rfl fun τ _ => hper τ
    _ = (mfact Δ : ℤ) * ∏ i ∈ range n, ((s + i : ℕ) : ℤ) := by
        rw [← sum_filter, ← mul_sum]
        congr 1
        have := sum_disj_pow n s
        exact_mod_cast this

end AlonTarsiConstants
