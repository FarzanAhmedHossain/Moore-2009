/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Countryman
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.DefsLine
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom

/-!
# Moore 2009, Lemma 3.11 (`MA_ℵ₁`) and Remark 3.12 (ZFC)

J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131.

**Lemma 3.11** (`MA_ℵ₁`), as printed: if `C` is Countryman, there is an uncountable suborder
`C₀ ⊆ C` isomorphic to `C` such that every `x ∈ C ∖ C₀` lies in some `H ⊆ C` isomorphic to `ℚ`
no two elements of which have an element of `C₀` between them.

## Two problems with the printed statement

1. *It is trivially true*: `C₀ = C` satisfies it vacuously (`Moore2009.lemma_3_11_printed`,
   proved in ZFC). What §5 actually uses is that `C₀` leaves room: each point of `C₀` has, on
   each side, a copy of `ℚ` outside `C₀` with no point of `C₀` in between. This is what Moore's
   construction gives: from an isomorphism `φ : C ×ₗ ℚ ≃o C`, take `C₀ = φ[C × {0}]` and, for
   `c ∈ C`, the blocks `φ[{c} × (0, ∞)]` and `φ[{c} × (−∞, 0)]`. We record this as
   `Moore2009.IsRoomyCopy` and state the lemma in that form.
2. *The printed justification needs a surjection* (critic finding). Applying Theorem 1.3 (or its
   `MA_ℵ₁` analogue) to `A = C × ℚ` gives only an embedding `g : C × ℚ ↪ C`, and points of `C`
   outside the range of `g` get no `H`. The repair uses the isomorphism form of Theorem 1.1, which
   needs `C` to be `ℵ₁`-dense and non stationary (then so is `C ×ₗ ℚ`, which is Countryman by
   `IsCountryman.lexProd_rat` and contains `C`, so Theorem 1.1 gives `C ×ₗ ℚ ≃o C`). We add
   these hypotheses (`Moore2009.lemma_3_11_iso`, `Moore2009.lemma_3_11`); by Fact 2.3 every
   Countryman line contains such a suborder.

**Remark 3.12** (ZFC): such a pair `C₀ ⊆ C` exists without `MA_ℵ₁`. We state it for some
Countryman `C` (`Moore2009.remark_3_12`): e.g. `C = D ×ₗ ℚ` for a Countryman `D`, since
`ℚ ×ₗ ℚ ≃o ℚ` gives `C ×ₗ ℚ ≃o C`.
-/

@[expose] public section

universe u

namespace Moore2009

open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

variable {C : Type u} [LinearOrder C]

/-- No element of `C₀` lies strictly between two elements of `H`. -/
def NoPointBetween (C₀ H : Set C) : Prop :=
  ∀ h ∈ H, ∀ h' ∈ H, ∀ z ∈ C₀, ¬ (h < z ∧ z < h')

/-- The conclusion of **Lemma 3.11** as printed: `C₀` is an uncountable suborder of `C`
isomorphic to `C`, and every `x ∈ C ∖ C₀` lies in a copy `H ⊆ C` of `ℚ` with no element of `C₀`
between two elements of `H`. -/
def IsLemma311Pair (C₀ : Set C) : Prop :=
  ¬ C₀.Countable ∧ Nonempty (C₀ ≃o C) ∧
    ∀ x ∉ C₀, ∃ H : Set C, x ∈ H ∧ Nonempty (H ≃o ℚ) ∧ NoPointBetween C₀ H

/-- The form of **Lemma 3.11** used in §5: `IsLemma311Pair C₀`, and moreover every `x ∈ C₀` has
copies `H⁺ > x` and `H⁻ < x` of `ℚ`, disjoint from `C₀`, with no element of `C₀` between `x` and
a point of `H⁺` (resp. `H⁻`). -/
def IsRoomyCopy (C₀ : Set C) : Prop :=
  IsLemma311Pair C₀ ∧ ∀ x ∈ C₀,
    (∃ H : Set C, Disjoint H C₀ ∧ Nonempty (H ≃o ℚ) ∧
      ∀ h ∈ H, x < h ∧ ∀ z ∈ C₀, ¬ (x < z ∧ z < h)) ∧
    (∃ H : Set C, Disjoint H C₀ ∧ Nonempty (H ≃o ℚ) ∧
      ∀ h ∈ H, h < x ∧ ∀ z ∈ C₀, ¬ (h < z ∧ z < x))

/-- **Lemma 3.11** as printed (Moore 2009) holds trivially, in ZFC, for any uncountable `C`: take
`C₀ = C`. See the module docstring. -/
theorem lemma_3_11_printed [Uncountable C] : ∃ C₀ : Set C, IsLemma311Pair C₀ :=
  ⟨Set.univ, Set.countable_univ_iff.not.mpr not_countable,
    ⟨OrderIso.Set.univ⟩, fun _ hx ↦ (hx (Set.mem_univ _)).elim⟩

/-- The repaired core of **Lemma 3.11** (`MA_ℵ₁`): an `ℵ₁`-dense non stationary Countryman line
`C` is isomorphic to `C ×ₗ ℚ`. -/
theorem lemma_3_11_iso (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C) :
    Nonempty (C ×ₗ ℚ ≃o C) := by
  sorry

/-- **Lemma 3.11** (Moore 2009; `MA_ℵ₁`), corrected: if `C` is an `ℵ₁`-dense non stationary
Countryman line, there is `C₀ ⊆ C` in the sense of `IsRoomyCopy` (in particular, as printed). -/
theorem lemma_3_11 (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C) :
    ∃ C₀ : Set C, IsRoomyCopy C₀ := by
  sorry

/-- **Remark 3.12** (Moore 2009; ZFC): without `MA_ℵ₁`, there is a Countryman line `C` with a
suborder `C₀` as in Lemma 3.11 (in the strong form `IsRoomyCopy`). -/
theorem remark_3_12 :
    ∃ (C : Type u) (_ : LinearOrder C), IsCountryman C ∧ ∃ C₀ : Set C, IsRoomyCopy C₀ := by
  sorry

end Moore2009
