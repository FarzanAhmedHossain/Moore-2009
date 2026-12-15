/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.Defs
public import Moore2009.Souslin.Hard
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.LineTree
public import PaperLib.Topology.Order.SuslinLine.Defs

/-!
# Moore 2009, Fact 2.4 and the §3 remark "(H) excludes Souslin suborders"

J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131.

* `Moore2009.HasSouslinSuborder L`: some suborder `S ⊆ L`, with its own order topology, is a
  Souslin line (PaperLib's `TopologicalSpace.IsSuslinLine`: order topology, countable chain
  condition, not separable).
* `Moore2009.fact_2_4` (ZFC): a Countryman line contains no Souslin suborder.
* `Moore2009.fact_2_4_tree` (ZFC): the tree form, every uncountable `X ⊆ T_C` contains an
  uncountable antichain. `T_C` is the MR package's `Univ.Minimality.lineTree ι E` for a club `E`
  with the (corrected) bound of Fact 2.2.
* `Moore2009.fact_2_4_iff` (ZFC): the "Equivalently" of Fact 2.4, for an arbitrary Aronszajn line.
* `Moore2009.not_hasSouslinSuborder_of_hypH` (ZFC): §3, "(H) implies that A does not contain a
  Souslin suborder".

The MR package proves the tree form only under MA(ℵ₁) (`Univ.Minimality.exists_antichain`, via
Suslin's Hypothesis) and for special trees (`Univ.Minimality.exists_antichain_of_isSpecialTree`).
The ZFC proofs here are in `Moore2009/Souslin/`: a maximal family of weakly separated pairs is
uncountable in an Aronszajn line (`Souslin.exists_uncountable_sep`), and one chain of the
countable chain cover of `C × C` turns it into uncountably many disjoint intervals. The
"Equivalently" uses the classes of the nodes of `T_A` (`Souslin.not_isSuslinLine_of_antichains`)
and, conversely, the splitting points of a pruned Souslin subtree
(`Souslin.exists_isSuslinLine_of_noAC`).
-/

@[expose] public section

universe u

namespace Moore2009

open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
  Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

/-- `L` **contains a Souslin suborder**: some subset `S ⊆ L`, carrying the order topology of its
induced order (not the subspace topology), is a Souslin line in PaperLib's sense. -/
def HasSouslinSuborder (L : Type u) [LinearOrder L] : Prop :=
  ∃ S : Set L, @TopologicalSpace.IsSuslinLine S _ (Preorder.topology S)

/-- **Fact 2.4** (Moore 2009; ZFC), first sentence: a Countryman line does not contain a Souslin
suborder. -/
theorem fact_2_4 {C : Type u} [LinearOrder C] (hC : IsCountryman C) :
    ¬ HasSouslinSuborder C := by
  rintro ⟨S, hS⟩
  let _ : TopologicalSpace S := Preorder.topology S
  have hSc : ¬ S.Countable := fun h ↦ by
    have := hS.uncountable
    exact not_countable h.to_subtype
  exact Souslin.false_of_isSuslinLine hS (hC.subtype S hSc) (OrderIso.refl S).toOrderEmbedding

/-- **Fact 2.4** (Moore 2009; ZFC), tree form: if `C` is Countryman, `T_C` is the tree of Moore §2
(built from an enumeration `ι : C ≃ ω₁` and a club `E` with the bound of Fact 2.2, in its corrected
form `Δ(x,y) < next_E(min(ι x, ι y))`), then every uncountable `X ⊆ T_C` contains an uncountable
antichain. -/
theorem fact_2_4_tree {C : Type u} [LinearOrder C] (hC : IsCountryman C) (ι : C ≃ Omega1.{u})
    {E : Set Omega1.{u}} (hE : IsClub E)
    (hΔ : ∀ x y, x ≠ y → deltaA ι x y < nextE E (min (ι x) (ι y)))
    {X : Set (Node.{u} Bool)} (hX : X ⊆ lineTree ι E) (hXc : ¬ X.Countable) :
    ∃ X₀ ⊆ X, ¬ X₀.Countable ∧ IsAntichain (· ≤ ·) X₀ :=
  Souslin.exists_antichain_of_isCountryman hC hE hΔ hX hXc

/-- The "Equivalently" of **Fact 2.4** (Moore 2009; ZFC), for an arbitrary Aronszajn line `A`:
`A` contains no Souslin suborder iff every uncountable subset of its tree `T_A` contains an
uncountable antichain. -/
theorem fact_2_4_iff {A : Type u} [LinearOrder A] (hA : Order.IsAronszajnLine A)
    (ι : A ≃ Omega1.{u}) {E : Set Omega1.{u}} (hE : IsClub E)
    (hΔ : ∀ x y, x ≠ y → deltaA ι x y < nextE E (min (ι x) (ι y))) :
    ¬ HasSouslinSuborder A ↔
      ∀ X ⊆ lineTree ι E, ¬ X.Countable → ∃ X₀ ⊆ X, ¬ X₀.Countable ∧ IsAntichain (· ≤ ·) X₀ := by
  refine ⟨fun h ↦ ?_, fun h ⟨S, hS⟩ ↦ ?_⟩
  · -- a Souslin subtree of `T_A` yields a Souslin suborder of `A`
    intro X hX hXc
    by_contra hno
    refine h (Souslin.exists_isSuslinLine_of_noAC hA hE hΔ hX hXc fun Z hZ hZa ↦ ?_)
    by_contra hZc
    exact hno ⟨Z, hZ, hZc, hZa⟩
  · let _ : TopologicalSpace S := Preorder.topology S
    exact Souslin.not_isSuslinLine_of_antichains hA hE h S hS

/-- Moore 2009, §3, remark after hypothesis (H) (ZFC): if `C` is Countryman and every uncountable
suborder of `A` contains a copy of `C`, then `A` does not contain a Souslin suborder. -/
theorem not_hasSouslinSuborder_of_hypH {A C : Type u} [LinearOrder A] [LinearOrder C]
    (hC : IsCountryman C) (hH : HypH A C) : ¬ HasSouslinSuborder A := by
  rintro ⟨S, hS⟩
  let _ : TopologicalSpace S := Preorder.topology S
  have hSc : ¬ S.Countable := fun h ↦ by
    have := hS.uncountable
    exact not_countable h.to_subtype
  obtain ⟨g⟩ := hH S hSc
  exact Souslin.false_of_isSuslinLine hS hC g

end Moore2009
