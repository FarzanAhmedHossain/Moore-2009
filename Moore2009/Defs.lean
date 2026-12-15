/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Countryman
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.DefsLine

/-!
# Shared definitions for the Moore 2009 formalization

J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131.

This file holds the few definitions that more than one item file of `Moore2009/` uses. Everything
else is defined in the item file that needs it, so that the item files stay independent.

* `Moore2009.HypH A C`: hypothesis (H) of §3: every uncountable suborder of `A` contains a copy of
  `C`.

Conventions shared by all files (see also `Moore2009/Paper.lean`):
* "Aronszajn line" is PaperLib's `Order.IsAronszajnLine` and "Countryman" is the MR package's
  `IsCountryman` (the square is covered by countably many chains of the product order, which are
  Moore's "non decreasing relations").
* Moore represents an Aronszajn line as an ordering on `ω₁`. We keep the line as a type `A` and fix
  an enumeration `ιA : A ≃ Omega1`; `Univ.deltaA ιA` is Moore's `Δ_A`.
-/

@[expose] public section

universe u

namespace Moore2009

open Papers.martinez_ranero_wqo_aronszajn_lines_2011

/-- **Hypothesis (H)** (Moore 2009, §3): every uncountable suborder `X` of `A` contains an
isomorphic copy of `C`. This is the hypothesis of the MR package's `Univ.EmbedOfH`. -/
def HypH (A : Type u) [LinearOrder A] (C : Type u) [LinearOrder C] : Prop :=
  ∀ X : Set A, ¬ X.Countable → Nonempty (C ↪o X)

end Moore2009
