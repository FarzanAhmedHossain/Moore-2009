/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.ClubIso.KeyLemma
public import Moore2009.Thm11
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.Main
public import PaperLib.SetTheory.IteratedProperForcing.Semiproper

/-!
# Theorem 1.1 from `MA_ℵ₁` and club isomorphism of normal Aronszajn trees

J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), Theorem 1.1, rests on an
orientation lemma (`Moore2009.CountrymanOrientation`: for Countryman lines `C`, `D`, one of
`C ⊕ D`, `C ⊕ (−D)` is Countryman) which does not follow from `MA_ℵ₁` alone (J. T. Moore and
S. Todorčević, arXiv:2610.05574, Theorem 4.3(2) and Remark 4.4; L. Polymeris, arXiv:2610.05582,
Theorem A). The extra hypothesis "any two normal Aronszajn trees are club isomorphic" is named by
Polymeris (abstract and introduction; footnote 2 notes that it closes the gap in *Walks on
ordinals* 2.1.13) and by J. Krueger and E. Martinez Mendoza (arXiv:2607.23757, introduction and
footnote 4). Moore–Todorčević's statement that any two Aronszajn trees are club isomorphic
(their §1, statement (1)) implies it. This file proves the orientation lemma, hence Theorem 1.1,
from `MA_ℵ₁` and that hypothesis.

## Main declarations

* `Moore2009.ClubIsoHyp`: any two normal Aronszajn trees (in the form `S ↾ E₀`,
  `Moore2009.IsNormalOn`) are club isomorphic.
* `Moore2009.clubIsoHyp_of_pfa`: PFA implies `ClubIsoHyp` (via the MR package's
  `ClubIso.exists_clubIso`); `Moore2009.clubIsoHyp_iff`: the hypothesis is equivalent to club
  isomorphism of any two pruned Aronszajn trees `S, T ⊆ 2^{<ω₁}`.
* `Moore2009.orientation_of_isClubIso`: `MA_ℵ₁` and a club isomorphism between any tree
  representations of Countryman lines `C`, `D` give the orientation of `C`, `D`.
* `Moore2009.countrymanOrientation_of_ma_clubIso`: `MA_ℵ₁` and `ClubIsoHyp` imply the orientation
  lemma.
* `Moore2009.theorem_1_1_basis_clubIso`, `Moore2009.theorem_1_1_clubIso`: Theorem 1.1 (the basis
  clause and the isomorphism form) from `MA_ℵ₁` and `ClubIsoHyp`.

That the textbook statement for abstract trees (`Moore2009.StdClubIsoHyp`) implies `ClubIsoHyp`
is proved in `Moore2009/ClubIso/Std.lean` (`Moore2009.clubIsoHyp_of_std`). Theorem 1.1 from
`MA_ℵ₁` and the weaker (2′) of Krueger–Martinez Mendoza (`Moore2009.ClubIsoHyp2`) is in
`Moore2009/ClubIso/Weak.lean` and `Moore2009/ClubIso/WeakStd.lean`
(`Moore2009.theorem_1_1_clubIso2`, `Moore2009.theorem_1_1_stdClubIso2`); this is a strengthening
made in this formalization.

## Proof of the orientation lemma

The argument was written for this formalization. Represent `C` and `D` by pruned Aronszajn trees
`T_C`, `T_D ⊆ 2^{<ω₁}` with tree-monotone labellings (Moore's trees of §2,
`Moore2009.Orient.exists_treeRep`), and let `F : T_C ↾ E → T_D ↾ E` be a club isomorphism. On
`T_C ↾ E` there are two tree-monotone labellings, by `C` and (through `F`) by `D`. Take an
uncountable antichain `Y ⊆ T_C ↾ E` (`T_C` is special under `MA_ℵ₁`). If the poset of finite
subsets of `Y` on which the two labellings agree is c.c.c., `MA_ℵ₁` gives an uncountable set on
which they agree, hence an uncountable increasing partial map `C → D`, and minimality of `C`
gives `C ↪o D`. Otherwise an uncountable antichain of that poset yields an uncountable antichain
on which the labellings disagree (`Moore2009.Orient.exists_reversing_of_antichain`), and the same
argument gives `C ↪o −D`.
-/

@[expose] public section

universe u

namespace Moore2009

open Set Order
open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

/-- **Club isomorphism of normal Aronszajn trees**: any two normal Aronszajn trees are club
isomorphic (the hypothesis added to `MA_ℵ₁` by Polymeris, abstract and footnote 2, and by
Krueger–Martinez Mendoza, introduction and footnote 4; it also follows from Moore–Todorčević's
statement (1) that any two Aronszajn trees are club isomorphic).

The trees quantified over are `S ↾ E₀` and `T ↾ E₀` for `S, T ⊆ 2^{<ω₁}` and a club `E₀` with
`IsNormalOn S E₀` and `IsNormalOn T E₀`; the conclusion is an order isomorphism
`S ↾ E ≃o T ↾ E` for a club `E`.

*The standard statement implies this one*: `Moore2009.clubIsoHyp_of_std`
(`Moore2009/ClubIso/Std.lean`) proves that the textbook statement for abstract trees
(`Moore2009.StdClubIsoHyp`, under any of the usual conventions for normality) implies
`ClubIsoHyp`: `S ↾ E₀` is an infinitely splitting normal Aronszajn tree whose level `α` is level
`e α` of `S` (`e` the enumeration of `E₀`), and a club isomorphism of `S ↾ E₀` and `T ↾ E₀` on a
club `F` of levels is an order isomorphism `S ↾ e[F] ≃o T ↾ e[F]`. The class of trees used here
is a subclass of the normal Aronszajn trees, which only weakens the hypothesis.

The conclusion is a bare order isomorphism. This is no stronger than the usual notion (a
height preserving tree embedding of `S ↾ E` onto `T ↾ E`): a strictly monotone, height
preserving bijection `f` between trees also reflects `<` (if `f s < f t`, the predecessor `t'`
of `t` at the height of `s` has `f t' < f t` at the height of `f s`, so `f t' = f s` and
`t' = s`). That it preserves lengths is proved
(`Moore2009.len_eq_of_orderIso`). The class is nonempty in ZFC
(`Moore2009.exists_isNormalOn_cohTree`), any two pruned Aronszajn trees are normal on a common club
(`Moore2009.exists_isNormalOn₂`, which gives `Moore2009.clubIsoHyp_iff`), and the hypothesis
holds under PFA (`Moore2009.clubIsoHyp_of_pfa`). -/
def ClubIsoHyp : Prop :=
  ∀ ⦃S T : Set (Node.{u} Bool)⦄ ⦃E₀ : Set Omega1.{u}⦄, IsNormalOn S E₀ → IsNormalOn T E₀ →
    ∃ E : Set Omega1.{u}, IsClub E ∧ Nonempty (restrictClub S E ≃o restrictClub T E)

/-- PFA implies `ClubIsoHyp` (the MR package's club isomorphism theorem for pruned Aronszajn
trees, `ClubIso.exists_clubIso'`). -/
theorem clubIsoHyp_of_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) : ClubIsoHyp.{u} :=
  fun _ _ _ hS hT ↦ ClubIso.exists_clubIso' hPFA hS.isATree hT.isATree hS.isPruned hT.isPruned

@[inherit_doc clubIsoHyp_of_pfa]
alias ClubIsoHyp_of_pfa := clubIsoHyp_of_pfa

/-- Under `ClubIsoHyp`, any two pruned Aronszajn trees of binary sequences are club isomorphic,
by a length preserving map of nodes. -/
theorem ClubIsoHyp.exists_isClubIso (h : ClubIsoHyp.{u}) {S T : Set (Node.{u} Bool)}
    (hS : IsATree S) (hSp : IsPruned S) (hT : IsATree T) (hTp : IsPruned T) :
    ∃ E : Set Omega1.{u}, IsClub E ∧ ∃ F, BasisN.IsClubIso S T E F := by
  obtain ⟨E₀, hNS, hNT⟩ := exists_isNormalOn₂ hS hSp hT hTp
  obtain ⟨E, hE, ⟨G⟩⟩ := h hNS hNT
  exact ⟨E, hE, _, BasisN.IsClubIso.ofOrderIso G (len_eq_of_orderIso hS.isLowerSet
    hT.isLowerSet G)⟩

/-- `ClubIsoHyp` is club isomorphism of any two pruned Aronszajn trees of binary sequences: the
normality requirements add no strength. -/
theorem clubIsoHyp_iff : ClubIsoHyp.{u} ↔
    ∀ ⦃S T : Set (Node.{u} Bool)⦄, IsATree S → IsPruned S → IsATree T → IsPruned T →
      ∃ E : Set Omega1.{u}, IsClub E ∧ Nonempty (restrictClub S E ≃o restrictClub T E) := by
  refine ⟨fun h S T hS hSp hT hTp ↦ ?_, fun h _ _ _ hN hN' ↦
    h hN.isATree hN.isPruned hN'.isATree hN'.isPruned⟩
  obtain ⟨E₀, hNS, hNT⟩ := exists_isNormalOn₂ hS hSp hT hTp
  exact h hNS hNT

/-- `MA_ℵ₁`: if `κ` is injective on an uncountable set `W` with values in a Countryman line `C`,
and `g` is increasing along `κ` on `W`, then `C` embeds into the target of `g` (minimality of
Countryman lines). -/
theorem nonempty_orderEmbedding_of_label
    (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) {C : Type u} [LinearOrder C]
    (hC : IsCountryman C) {L : Type*} [LinearOrder L] {α : Type*} {W : Set α}
    (hW : ¬ W.Countable) (κ : α → C) (hinj : Set.InjOn κ W) (g : α → L)
    (hg : ∀ w ∈ W, ∀ w' ∈ W, κ w < κ w' → g w < g w') : Nonempty (C ↪o L) := by
  have hSunc : ¬ (κ '' W).Countable := fun hc ↦
    hW ((mapsTo_image κ W).countable_of_injOn hinj hc)
  have hS' : Uncountable ↥(κ '' W) :=
    not_countable_iff.mp fun h ↦ hSunc (Set.countable_coe_iff.mp h)
  obtain ⟨h⟩ := Univ.mooreMinimality hMA C hC (κ '' W) hS'
  let φ : ↥(κ '' W) → L := fun x ↦ g (Classical.choose x.2)
  have hφ : StrictMono φ := by
    intro x y hxy
    have hx := Classical.choose_spec x.2
    have hy := Classical.choose_spec y.2
    refine hg _ hx.1 _ hy.1 ?_
    rw [hx.2, hy.2]
    exact hxy
  exact ⟨h.trans (OrderEmbedding.ofStrictMono φ hφ)⟩

/-- **Orientation from a club isomorphism of representing trees** (`MA_ℵ₁`): if `RC`, `RD` are
tree representations of the Countryman lines `C`, `D` (any pruned Aronszajn trees with
tree-monotone labellings; the labels need not cover `C` or `D`) and `F` is a club isomorphism
`RC.T ↾ E → RD.T ↾ E`, then one of `C ⊕ D`, `C ⊕ (−D)` is Countryman. The argument produces an
uncountable set of nodes on which the labels give an increasing (or decreasing) partial map
`C → D`, and `nonempty_orderEmbedding_of_label` (minimality of `C`) turns it into an embedding
of `C` (no Countryman property of the labelled suborders is needed). -/
theorem orientation_of_isClubIso
    (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {C D : Type u} [LinearOrder C] [LinearOrder D] (hC : IsCountryman C) (hD : IsCountryman D)
    (RC : Orient.TreeRep C) (RD : Orient.TreeRep D) {E : Set Omega1.{u}} (hE : IsClub E)
    {F : Node.{u} Bool → Node.{u} Bool} (hF : BasisN.IsClubIso RC.T RD.T E F) :
    IsCountryman (C ⊕ₗ D) ∨ IsCountryman (C ⊕ₗ Dᵒᵈ) := by
  have h1 : Orient.MonoLabel (Orient.clubSet RC.T E) RC.ext :=
    RC.monoLabel.mono Orient.clubSet_subset
  have h2 : Orient.MonoLabel (Orient.clubSet RC.T E) (RD.ext ∘ F) :=
    RD.monoLabel.comp_isClubIso hF
  have hspec := ClubIso.isSpecialTree_of_martinsAxiom hMA RC.isATree
  obtain ⟨c, hc⟩ := isSpecialTree_iff_exists_isSpecializing.mp hspec
  obtain ⟨Y, hYR, hYu, hYa⟩ := exists_antichain_of_isSpecialTree hspec
    (sep_subset RC.T fun s ↦ s.len ∈ E)
    (BasisN.not_countable_restrict RC.isPruned (ClubIso.IsATree.bot_mem RC.isATree) hE)
  have hinj : ∀ W ⊆ Orient.clubSet RC.T E, IsAntichain (· ≤ ·) W → Set.InjOn RC.ext W := by
    intro W hWR hWa s hs t ht h
    by_contra hne
    exact h1.ne (hWR hs) (hWR ht) ⟨hWa hs ht hne, hWa ht hs (Ne.symm hne)⟩ h
  by_cases hccc : Order.HasCountableChainCondition (Orient.AgreeCond Y RC.ext (RD.ext ∘ F))
  · obtain ⟨Y', hY'Y, hY'u, hY'⟩ := Orient.exists_agree_of_hasCCC hMA RC.isATree
      (hYR.trans Orient.clubSet_subset) hYu hccc
    obtain ⟨f⟩ := nonempty_orderEmbedding_of_label hMA hC hY'u RC.ext
      (hinj Y' (hY'Y.trans hYR) (hYa.subset hY'Y)) (RD.ext ∘ F)
      fun w hw w' hw' h ↦ (hY' w hw w' hw').mp h
    exact Or.inl (isCountryman_sumLex_of_orderEmbedding hD f)
  · rw [Order.hasCountableChainCondition_iff] at hccc
    push Not at hccc
    obtain ⟨𝒜, h𝒜, h𝒜u⟩ := hccc
    obtain ⟨Z, hZR, hZu, hZa, hZ⟩ := Orient.exists_reversing_of_antichain hC hD RC.isATree hc
      hE hYR h1 h2 h𝒜 h𝒜u
    obtain ⟨f⟩ := nonempty_orderEmbedding_of_label hMA hC hZu RC.ext (hinj Z hZR hZa)
      (fun s ↦ OrderDual.toDual (RD.ext (F s))) fun w hw w' hw' h ↦ by
        by_cases hne : w = w'
        · subst hne
          exact absurd h (lt_irrefl _)
        exact OrderDual.toDual_lt_toDual.mpr ((hZ w hw w' hw' hne).mp h)
    exact Or.inr (isCountryman_sumLex_of_orderEmbedding hD.orderDual f)

/-- **The orientation lemma from `MA_ℵ₁` and `ClubIsoHyp`**: for Countryman lines `C` and `D`,
one of `C ⊕ D` and `C ⊕ (−D)` is Countryman. -/
theorem countrymanOrientation_of_ma_clubIso
    (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) (hCI : ClubIsoHyp.{u}) :
    CountrymanOrientation.{u} := by
  intro C D _ _ hC hD
  obtain ⟨RC⟩ := Orient.exists_treeRep hC
  obtain ⟨RD⟩ := Orient.exists_treeRep hD
  obtain ⟨E, hE, F, hF⟩ :=
    hCI.exists_isClubIso RC.isATree RC.isPruned RD.isATree RD.isPruned
  exact orientation_of_isClubIso hMA hC hD RC RD hE hF

/-- **Theorem 1.1, basis clause** (Moore 2009), from `MA_ℵ₁` and `ClubIsoHyp`: for Countryman
lines `C` and `D`, `C` or `−C` embeds into `D`. -/
theorem theorem_1_1_basis_clubIso
    (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) (hCI : ClubIsoHyp.{u})
    {C : Type u} [LinearOrder C] (hC : IsCountryman C) {D : Type u} [LinearOrder D]
    (hD : IsCountryman D) : Nonempty (C ↪o D) ∨ Nonempty (Cᵒᵈ ↪o D) :=
  theorem_1_1_basis hMA (countrymanOrientation_of_ma_clubIso hMA hCI) hC hD

/-- **Theorem 1.1** (Moore 2009), from `MA_ℵ₁` and `ClubIsoHyp`: two `ℵ₁`-dense non stationary
Countryman lines are isomorphic or reverse isomorphic. -/
theorem theorem_1_1_clubIso (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hCI : ClubIsoHyp.{u}) {A C : Type u} [LinearOrder A] [LinearOrder C]
    (hA : IsCountryman A) (hAd : IsAleph1Dense A) (hAns : IsNonStationary A)
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C) :
    Nonempty (A ≃o C) ∨ Nonempty (A ≃o Cᵒᵈ) :=
  theorem_1_1 hMA (countrymanOrientation_of_ma_clubIso hMA hCI) hA hAd hAns hC hCd hCns

/-- Cross-check: the orientation lemma from PFA through `MA_ℵ₁` and `ClubIsoHyp`. (The existing
`Moore2009.countrymanOrientation_of_pfa` proves it through the PFA basis theorem.) -/
theorem countrymanOrientation_of_pfa_via_clubIso (hPFA : Forcing.ProperForcingAxiom.{u}) :
    CountrymanOrientation.{u} :=
  countrymanOrientation_of_ma_clubIso hPFA.martinsAxiom_aleph_one (clubIsoHyp_of_pfa hPFA)

end Moore2009
