/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Countryman

/-!
# Finite powers of a Countryman line (Moore 2009, proof of Lemma 3.4)

J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131. The proof of
Lemma 3.4 uses that "`C^{2n}` is the union of countably many non decreasing relations", i.e. that
finite powers of a Countryman line `C`, with the coordinatewise (product) order, are again covered
by countably many chains.

* `Moore2009.IsCountableChainUnion X`: the preorder `X` is covered by countably many chains.
* `Moore2009.isCountableChainUnion_pi`: `C^n = Fin n → C` (product order) is a countable union of
  chains, for every `n`.
* `Moore2009.isCountableChainUnion_pi_prod`: the form used in the paper, `(C^n)²`, i.e. `C^{2n}`:
  countably many non decreasing relations on `C^n` cover `(C^n)²`.

For `n = 2` this is the definition of `IsCountryman` (with `C × C` in place of `Fin 2 → C`).
-/

@[expose] public section

universe u

namespace Moore2009

open Papers.martinez_ranero_wqo_aronszajn_lines_2011

/-- The preorder `X` is the union of countably many chains (sets of pairwise `≤`-comparable
elements). For `X = C × C` with the product order these chains are Moore's "non decreasing
relations" on `C`. -/
def IsCountableChainUnion (X : Type*) [Preorder X] : Prop :=
  ∃ K : ℕ → Set X, (∀ p, ∃ m, p ∈ K m) ∧ ∀ m, IsChain (· ≤ ·) (K m)

/-- Finite powers of a Countryman line (Moore 2009, proof of Lemma 3.4; ZFC): for every `n`, the
power `C^n = Fin n → C` with the coordinatewise order is the union of countably many chains. -/
theorem isCountableChainUnion_pi {C : Type u} [LinearOrder C] (hC : IsCountryman C) (n : ℕ) :
    IsCountableChainUnion (Fin n → C) := by
  sorry

/-- "`C^{2n}` is the union of countably many non decreasing relations" (Moore 2009, proof of
Lemma 3.4; ZFC): the square of `C^n`, with the coordinatewise order, is the union of countably many
chains, i.e. countably many non decreasing relations on `C^n` cover `(C^n)²`. -/
theorem isCountableChainUnion_pi_prod {C : Type u} [LinearOrder C] (hC : IsCountryman C)
    (n : ℕ) : IsCountableChainUnion ((Fin n → C) × (Fin n → C)) := by
  sorry

end Moore2009
