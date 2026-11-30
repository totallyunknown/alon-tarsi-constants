/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# Latin arrays

A Latin array is a map `L : ι → κ → σ` whose rows and columns are injective. For `Fin n` index and symbol types
these are the Latin squares of order `n`.
-/

namespace LatinSquare

variable {ι κ σ : Type*}

/-- A Latin array: every row and every column is injective. -/
structure IsLatin (L : ι → κ → σ) : Prop where
  row_inj : ∀ i, Function.Injective (L i)
  col_inj : ∀ j, Function.Injective (fun i => L i j)

namespace IsLatin

variable {L : ι → κ → σ}

/-- If columns and symbols have the same cardinality, every row is a bijection. -/
lemma row_bij [Fintype κ] [Fintype σ] (hL : IsLatin L) (h : Fintype.card κ = Fintype.card σ) (i : ι) :
    Function.Bijective (L i) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨hL.row_inj i, h⟩

/-- If rows and symbols have the same cardinality, every column is a bijection. -/
lemma col_bij [Fintype ι] [Fintype σ] (hL : IsLatin L) (h : Fintype.card ι = Fintype.card σ) (j : κ) :
    Function.Bijective (fun i => L i j) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨hL.col_inj j, h⟩

end IsLatin

end LatinSquare
