/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Countryman
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.DefsLine
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.Main

/-!
# Moore 2009, Theorem 1.1 (`MA_ℵ₁`)

J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131, Theorem 1.1:
assuming `MA_ℵ₁`, every two `ℵ₁`-dense non stationary Countryman lines are isomorphic or reverse
isomorphic; in particular, for a Countryman line `C`, the lines `C` and `−C` form a two element
basis for the Countryman lines.

The MR package proves only the embedding form (`Univ.Minimality.embed_of_countryman`: under
`MA_ℵ₁`, if `A` is Countryman, `D` is `ℵ₁`-dense and non stationary, and `D ↪o A`, then
`A ↪o D`), and the basis clause only under PFA (`IsCountryman.equi_or_equi_orderDual`).

## The orientation gap and its repair

Moore's sketch (after Lemma 3.6) builds the c.c.c. poset `Q` from Lemma 3.6, whose hypothesis is
that `C` is isomorphic to a suborder of `A`; the sketch does not say where such an embedding
comes from. We supply it by Todorčević's `MA_ℵ₁` theorem (*Walks on ordinals and their
characteristics*, 2007, around Theorem 2.1.12; *Partitioning pairs of countable ordinals*, 1987):
for Countryman lines `C` and `D`, one of the lexicographic sums `C ⊕ D`, `C ⊕ (−D)` is Countryman
(`Moore2009.isCountryman_sumLex_or_sumLex_orderDual`). If `C ⊕ D` is Countryman then, by
minimality of Countryman lines under `MA_ℵ₁` (the MR package's `Univ.mooreMinimality`), the
Countryman line `C ⊕ D` embeds into its uncountable suborder `D`, so `C ↪o D`; similarly
`C ↪o −D`, i.e. `−C ↪o D`, in the other case. This gives the basis clause
(`Moore2009.theorem_1_1_basis`), and with it the orientation needed for Lemma 3.6.

* `Moore2009.isCountryman_sumLex_or_sumLex_orderDual`: the orientation lemma (`MA_ℵ₁`).
* `Moore2009.theorem_1_1_basis`: the basis clause of Theorem 1.1 (`MA_ℵ₁`).
* `Moore2009.theorem_1_1_of_orderEmbedding`: the isomorphism, given `C ↪o A` (`MA_ℵ₁`; the core
  of Moore's argument: Lemmas 3.6 and 3.10 and one application of `MA_ℵ₁`).
* `Moore2009.theorem_1_1`: **Theorem 1.1**.
-/

@[expose] public section

universe u

namespace Moore2009

open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

/-- The orientation lemma used to repair the proof of **Theorem 1.1** (Todorčević; `MA_ℵ₁`): if
`C` and `D` are Countryman lines, then the lexicographic sum `C ⊕ D` or the lexicographic sum
`C ⊕ (−D)` is Countryman. -/
theorem isCountryman_sumLex_or_sumLex_orderDual
    (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {C D : Type u} [LinearOrder C] [LinearOrder D] (hC : IsCountryman C) (hD : IsCountryman D) :
    IsCountryman (C ⊕ₗ D) ∨ IsCountryman (C ⊕ₗ Dᵒᵈ) := by
  sorry

/-- **Theorem 1.1** (Moore 2009; `MA_ℵ₁`), the basis clause: if `C` is a Countryman line, then
`C` and `−C` form a two element basis for the Countryman lines, i.e. every Countryman line `D`
contains an isomorphic copy of `C` or of `−C`. -/
theorem theorem_1_1_basis (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {C : Type u} [LinearOrder C] (hC : IsCountryman C) {D : Type u} [LinearOrder D]
    (hD : IsCountryman D) : Nonempty (C ↪o D) ∨ Nonempty (Cᵒᵈ ↪o D) := by
  -- `C ⊕ X` Countryman and `X` uncountable give `C ↪o X`, by minimality of `C ⊕ X`
  have key : ∀ (X : Type u) [LinearOrder X], Uncountable X → IsCountryman (C ⊕ₗ X) →
      Nonempty (C ↪o X) := by
    intro X _ hX h
    let i : C ↪o C ⊕ₗ X :=
      OrderEmbedding.ofStrictMono (fun c ↦ toLex (Sum.inl c))
        fun _ _ h ↦ Sum.Lex.inl_lt_inl_iff.mpr h
    let j := PaperLib.Order.Laver.inrEmb C X
    have hS : Uncountable (Set.range j) := j.orderIso.toEquiv.uncountable_iff.mp hX
    obtain ⟨g⟩ := mooreMinimality hMA _ h _ hS
    exact ⟨i.trans (g.trans j.orderIso.symm.toOrderEmbedding)⟩
  rcases isCountryman_sumLex_or_sumLex_orderDual hMA hC hD with h | h
  · exact Or.inl (key D hD.uncountable h)
  · obtain ⟨f⟩ := key Dᵒᵈ hD.orderDual.uncountable h
    exact Or.inr ⟨f.dual.trans (OrderIso.dualDual D).symm.toOrderEmbedding⟩

/-- The core of **Theorem 1.1** (Moore 2009; `MA_ℵ₁`): if `A` and `C` are `ℵ₁`-dense non
stationary Countryman lines and `C` is isomorphic to a suborder of `A`, then `A` and `C` are
isomorphic. (Moore: Lemma 3.6 makes `Q` c.c.c., Lemma 3.10 gives the dense sets `D_α`, `R_β`, and
`MA_ℵ₁` gives a filter meeting them, whose union is an isomorphism.) -/
theorem theorem_1_1_of_orderEmbedding
    (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {A C : Type u} [LinearOrder A] [LinearOrder C]
    (hA : IsCountryman A) (hAd : IsAleph1Dense A) (hAns : IsNonStationary A)
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C)
    (f : C ↪o A) : Nonempty (A ≃o C) := by
  sorry

/-- **Theorem 1.1** (Moore 2009; `MA_ℵ₁`): every two `ℵ₁`-dense non stationary Countryman lines
are either isomorphic or reverse isomorphic. -/
theorem theorem_1_1 (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {A C : Type u} [LinearOrder A] [LinearOrder C]
    (hA : IsCountryman A) (hAd : IsAleph1Dense A) (hAns : IsNonStationary A)
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C) :
    Nonempty (A ≃o C) ∨ Nonempty (A ≃o Cᵒᵈ) := by
  sorry

end Moore2009
