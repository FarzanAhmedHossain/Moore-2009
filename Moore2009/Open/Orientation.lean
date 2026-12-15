/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.Thm11

/-!
# Open: the `MA_ℵ₁` orientation lemma, and Theorem 1.1 from `MA_ℵ₁` alone

**This file is not part of the verified formalization.** It is not imported by
`Moore2009.Paper` (nor by the root module `Moore2009`), it belongs to the separate library
`Moore2009Open`, and it contains a `sorry`.

What is missing: a proof, from `MA_ℵ₁`, of `Moore2009.CountrymanOrientation` (for Countryman
lines `C`, `D`, the lexicographic sum `C ⊕ D` or `C ⊕ (−D)` is Countryman). Under `MA_ℵ₁` this
is equivalent to the basis clause of Moore's Theorem 1.1
(`Moore2009.isCountryman_sumLex_or_sumLex_orderDual_iff`); it is a Todorčević-style `MA_ℵ₁`
theorem that Moore's paper does not prove (his sketch of Theorem 1.1 applies Lemma 3.6, which
assumes that `C` already embeds into `A`). A proof needs a new c.c.c. argument (one of the two
posets of finite order preserving, resp. order reversing, maps respecting a club is c.c.c.) that
neither the paper nor the Martinez-Ranero package supplies.

Everything else in Theorem 1.1 is proved: `Moore2009.theorem_1_1_of_orderEmbedding` (the
isomorphism given `C ↪o A`, `MA_ℵ₁` only), `Moore2009.theorem_1_1` (`MA_ℵ₁` plus the orientation
lemma), `Moore2009.theorem_1_1_of_pfa` (PFA). Filling the `sorry` below makes `theorem_1_1_ma`
and `theorem_1_1_basis_ma` unconditional `MA_ℵ₁` theorems.
-/

@[expose] public section

universe u

namespace Moore2009

open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

/-- OPEN (`MA_ℵ₁`): the orientation lemma. -/
theorem countrymanOrientation_of_ma
    (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) :
    CountrymanOrientation.{u} := by
  sorry

/-- **Theorem 1.1** (`MA_ℵ₁`), basis clause, from `MA_ℵ₁` alone (depends on the open lemma). -/
theorem theorem_1_1_basis_ma (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {C : Type u} [LinearOrder C] (hC : IsCountryman C) {D : Type u} [LinearOrder D]
    (hD : IsCountryman D) : Nonempty (C ↪o D) ∨ Nonempty (Cᵒᵈ ↪o D) :=
  theorem_1_1_basis hMA (countrymanOrientation_of_ma hMA) hC hD

/-- **Theorem 1.1** (`MA_ℵ₁`), from `MA_ℵ₁` alone (depends on the open lemma). -/
theorem theorem_1_1_ma (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {A C : Type u} [LinearOrder A] [LinearOrder C]
    (hA : IsCountryman A) (hAd : IsAleph1Dense A) (hAns : IsNonStationary A)
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C) :
    Nonempty (A ≃o C) ∨ Nonempty (A ≃o Cᵒᵈ) :=
  theorem_1_1 hMA (countrymanOrientation_of_ma hMA) hA hAd hAns hC hCd hCns

end Moore2009
