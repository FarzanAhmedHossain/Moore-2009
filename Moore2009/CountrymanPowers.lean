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
* `Moore2009.isCountableChainUnion_of_coord`: the common argument, for orders induced
  coordinatewise by finitely many maps into `C`.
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

/-- Abstract form of the argument: if the order of `X` is the coordinatewise order induced by
finitely many maps `f i : X → C` into a Countryman line, then `X` is a countable union of chains.
An element `x` is classified by the indices of the chains of `C × C` containing the pairs
`(f k x, f l x)`; two incomparable elements of the same class would yield two incomparable pairs
in one chain. -/
theorem isCountableChainUnion_of_coord {C : Type u} [LinearOrder C] (hC : IsCountryman C)
    {X : Type*} [Preorder X] {ι : Type*} [Finite ι] (f : ι → X → C)
    (hf : ∀ x y, x ≤ y ↔ ∀ i, f i x ≤ f i y) : IsCountableChainUnion X := by
  obtain ⟨K, hcov, hK⟩ := hC.exists_isChain
  choose j hj using hcov
  let S : (ι → ι → ℕ) → Set X := fun σ ↦ {x | ∀ k l, j (f k x, f l x) = σ k l}
  obtain ⟨e, he⟩ := exists_surjective_nat (ι → ι → ℕ)
  refine ⟨fun m ↦ S (e m), fun x ↦ ?_, fun m ↦ ?_⟩
  · obtain ⟨m, hm⟩ := he fun k l ↦ j (f k x, f l x)
    exact ⟨m, fun k l ↦ by rw [hm]⟩
  · intro x hx y hy _
    by_contra h
    simp only [not_or, hf, not_forall, not_le] at h
    obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := h
    have hpx : (f l x, f k x) ∈ K (e m l k) := by rw [← hx l k]; exact hj _
    have hpy : (f l y, f k y) ∈ K (e m l k) := by rw [← hy l k]; exact hj _
    rcases (hK (e m l k)).total hpx hpy with h | h
    · exact absurd h.2 (not_le.2 hk)
    · exact absurd h.1 (not_le.2 hl)

/-- Finite powers of a Countryman line (Moore 2009, proof of Lemma 3.4; ZFC): for every `n`, the
power `C^n = Fin n → C` with the coordinatewise order is the union of countably many chains. -/
theorem isCountableChainUnion_pi {C : Type u} [LinearOrder C] (hC : IsCountryman C) (n : ℕ) :
    IsCountableChainUnion (Fin n → C) :=
  isCountableChainUnion_of_coord hC (fun i x ↦ x i) fun _ _ ↦ Pi.le_def

/-- "`C^{2n}` is the union of countably many non decreasing relations" (Moore 2009, proof of
Lemma 3.4; ZFC): the square of `C^n`, with the coordinatewise order, is the union of countably many
chains, i.e. countably many non decreasing relations on `C^n` cover `(C^n)²`. -/
theorem isCountableChainUnion_pi_prod {C : Type u} [LinearOrder C] (hC : IsCountryman C)
    (n : ℕ) : IsCountableChainUnion ((Fin n → C) × (Fin n → C)) :=
  isCountableChainUnion_of_coord hC (ι := Fin n ⊕ Fin n)
    (fun i x ↦ Sum.elim x.1 x.2 i) fun x y ↦ by
      simp [Prod.le_def, Pi.le_def, Sum.forall]

end Moore2009
