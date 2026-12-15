/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.ClubIso.Main

/-!
# Theorem 1.1 from `MA_ℵ₁` and club isomorphism of normal subtrees

J. Krueger and E. Martinez Mendoza (arXiv:2607.23757, introduction, statement (2′)) consider the
weakening of "any two normal Aronszajn trees are club isomorphic" to "any two normal Aronszajn
trees contain normal downwards closed subtrees which are club isomorphic". They use it for the
implication from the club isomorphism statement to Shelah's conjecture, not for Moore's
Theorem 1.1. This file shows that the weakening also suffices, together with `MA_ℵ₁`, for the
orientation lemma and hence for Theorem 1.1. This is a mild strengthening of
`Moore2009.theorem_1_1_clubIso` made in this formalization; it is not stated in the literature.
(Krueger–Martinez Mendoza note that (2′) is consistent with CH; our theorems still assume
`MA_ℵ₁`, and nothing is claimed about Theorem 1.1 under CH.)

## Main declarations

* `Moore2009.ClubIsoHyp2`: the analogue of (2′) for the trees `S ↾ E₀` of `Moore2009.ClubIsoHyp`:
  `S` and `T` contain lower pruned Aronszajn subtrees `S'`, `T'` with `S' ↾ E ≃o T' ↾ E` for a
  club `E`. The subtrees are asked to be lower sets, uncountable, pruned and Aronszajn, not
  normal; this only weakens the hypothesis.
* `Moore2009.clubIsoHyp2_of_clubIsoHyp`: `ClubIsoHyp → ClubIsoHyp2`.
* `Moore2009.countrymanOrientation_of_ma_clubIso2`, `Moore2009.theorem_1_1_basis_clubIso2`,
  `Moore2009.theorem_1_1_clubIso2`: the orientation lemma and Theorem 1.1 from `MA_ℵ₁` and
  `ClubIsoHyp2`.

The abstract form of (2′) and its bridge to `ClubIsoHyp2` are in `Moore2009/ClubIso/WeakStd.lean`.

## Proof

Represent `C`, `D` by pruned Aronszajn trees `T_C`, `T_D` (`Moore2009.Orient.exists_treeRep`),
apply `ClubIsoHyp2` to get club isomorphic pruned Aronszajn subtrees, restrict the
representations to them (`Moore2009.Orient.TreeRep.restrict`) and apply
`Moore2009.orientation_of_isClubIso`, whose minimality argument does not need the labels of the
subtrees to cover `C` or `D`.
-/

@[expose] public section

universe u

namespace Moore2009

open Set Order
open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

/-- A lower, uncountable subset of an Aronszajn tree of sequences is an Aronszajn tree. -/
theorem isATree_of_subset {β : Type} {S S' : Set (Node.{u} β)} (hS : IsATree S)
    (hsub : S' ⊆ S) (hl : IsLowerSet S') (hu : ¬ S'.Countable) : IsATree S' :=
  ⟨hl, hu, fun α ↦ (hS.countable_level α).mono fun _ h ↦
    mem_level.mpr ⟨hsub (mem_level.mp h).1, (mem_level.mp h).2⟩,
    fun c hc hch ↦ hS.countable_of_isChain c (hc.trans hsub) hch⟩

/-- **(2′) for trees of sequences**: any two normal Aronszajn trees `S ↾ E₀`, `T ↾ E₀` (as in
`Moore2009.ClubIsoHyp`) contain downwards closed subtrees which are club isomorphic.

The subtrees are given as `S' ⊆ S`, `T' ⊆ T` which are lower sets, uncountable, with countable
levels and no uncountable chain (`IsATree`) and pruned, and the conclusion is an order
isomorphism `S' ↾ E ≃o T' ↾ E` for a club `E`. Krueger–Martinez Mendoza (arXiv:2607.23757,
introduction, (2′)) ask the subtrees to be normal; here less is asked of them (no splitting and
no root or limit-level condition relative to `E₀`), which only weakens the hypothesis. That the
abstract (2′) implies this statement is `Moore2009.clubIsoHyp2_of_std2Inf`. -/
def ClubIsoHyp2 : Prop :=
  ∀ ⦃S T : Set (Node.{u} Bool)⦄ ⦃E₀ : Set Omega1.{u}⦄, IsNormalOn S E₀ → IsNormalOn T E₀ →
    ∃ S' T' : Set (Node.{u} Bool), S' ⊆ S ∧ T' ⊆ T ∧
      IsATree S' ∧ IsPruned S' ∧ IsATree T' ∧ IsPruned T' ∧
      ∃ E : Set Omega1.{u}, IsClub E ∧ Nonempty (restrictClub S' E ≃o restrictClub T' E)

/-- `ClubIsoHyp` implies `ClubIsoHyp2` (take `S' = S`, `T' = T`). -/
theorem clubIsoHyp2_of_clubIsoHyp (h : ClubIsoHyp.{u}) : ClubIsoHyp2.{u} :=
  fun S T _ hS hT ↦ ⟨S, T, subset_rfl, subset_rfl, hS.isATree, hS.isPruned, hT.isATree,
    hT.isPruned, h hS hT⟩

/-- PFA implies `ClubIsoHyp2`. -/
theorem clubIsoHyp2_of_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) : ClubIsoHyp2.{u} :=
  clubIsoHyp2_of_clubIsoHyp (clubIsoHyp_of_pfa hPFA)

/-- Under `ClubIsoHyp2`, any two pruned Aronszajn trees of binary sequences contain pruned
Aronszajn subtrees which are club isomorphic by a length preserving map of nodes. -/
theorem ClubIsoHyp2.exists_isClubIso (h : ClubIsoHyp2.{u}) {S T : Set (Node.{u} Bool)}
    (hS : IsATree S) (hSp : IsPruned S) (hT : IsATree T) (hTp : IsPruned T) :
    ∃ S' T' : Set (Node.{u} Bool), S' ⊆ S ∧ T' ⊆ T ∧ IsATree S' ∧ IsPruned S' ∧
      IsATree T' ∧ IsPruned T' ∧ ∃ E : Set Omega1.{u}, IsClub E ∧
        ∃ F, BasisN.IsClubIso S' T' E F := by
  obtain ⟨E₀, hNS, hNT⟩ := exists_isNormalOn₂ hS hSp hT hTp
  obtain ⟨S', T', h1, h2, hSa, hSp', hTa, hTp', E, hE, ⟨G⟩⟩ := h hNS hNT
  exact ⟨S', T', h1, h2, hSa, hSp', hTa, hTp', E, hE, _, BasisN.IsClubIso.ofOrderIso G
    (len_eq_of_orderIso hSa.isLowerSet hTa.isLowerSet G)⟩

/-- `ClubIsoHyp2` for pruned Aronszajn trees of binary sequences: the normality requirements on
the input trees add no strength. -/
theorem clubIsoHyp2_iff : ClubIsoHyp2.{u} ↔
    ∀ ⦃S T : Set (Node.{u} Bool)⦄, IsATree S → IsPruned S → IsATree T → IsPruned T →
      ∃ S' T' : Set (Node.{u} Bool), S' ⊆ S ∧ T' ⊆ T ∧ IsATree S' ∧ IsPruned S' ∧
        IsATree T' ∧ IsPruned T' ∧ ∃ E : Set Omega1.{u}, IsClub E ∧
          Nonempty (restrictClub S' E ≃o restrictClub T' E) := by
  refine ⟨fun h S T hS hSp hT hTp ↦ ?_, fun h _ _ _ hN hN' ↦
    h hN.isATree hN.isPruned hN'.isATree hN'.isPruned⟩
  obtain ⟨E₀, hNS, hNT⟩ := exists_isNormalOn₂ hS hSp hT hTp
  exact h hNS hNT

/-- The subtrees given by `ClubIsoHyp2` are themselves normal on some common club `E₀'` (in
general different from `E₀`). -/
theorem ClubIsoHyp2.exists_isNormalOn {S' T' : Set (Node.{u} Bool)} (hSa : IsATree S')
    (hSp : IsPruned S') (hTa : IsATree T') (hTp : IsPruned T') :
    ∃ E₀' : Set Omega1.{u}, IsNormalOn S' E₀' ∧ IsNormalOn T' E₀' :=
  exists_isNormalOn₂ hSa hSp hTa hTp

/-- **The orientation lemma from `MA_ℵ₁` and `ClubIsoHyp2`**: for Countryman lines `C` and `D`,
one of `C ⊕ D` and `C ⊕ (−D)` is Countryman. (A strengthening of
`Moore2009.countrymanOrientation_of_ma_clubIso` made in this formalization.) -/
theorem countrymanOrientation_of_ma_clubIso2
    (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) (hCI : ClubIsoHyp2.{u}) :
    CountrymanOrientation.{u} := by
  intro C D _ _ hC hD
  obtain ⟨RC⟩ := Orient.exists_treeRep hC
  obtain ⟨RD⟩ := Orient.exists_treeRep hD
  obtain ⟨S', T', hS', hT', hSa, hSp, hTa, hTp, E, hE, F, hF⟩ :=
    hCI.exists_isClubIso RC.isATree RC.isPruned RD.isATree RD.isPruned
  exact orientation_of_isClubIso hMA hC hD (RC.restrict S' hS' hSa hSp)
    (RD.restrict T' hT' hTa hTp) hE hF

/-- **Theorem 1.1, basis clause**, from `MA_ℵ₁` and `ClubIsoHyp2`: for Countryman lines `C` and
`D`, `C` or `−C` embeds into `D`. -/
theorem theorem_1_1_basis_clubIso2
    (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) (hCI : ClubIsoHyp2.{u})
    {C : Type u} [LinearOrder C] (hC : IsCountryman C) {D : Type u} [LinearOrder D]
    (hD : IsCountryman D) : Nonempty (C ↪o D) ∨ Nonempty (Cᵒᵈ ↪o D) :=
  theorem_1_1_basis hMA (countrymanOrientation_of_ma_clubIso2 hMA hCI) hC hD

/-- **Theorem 1.1**, from `MA_ℵ₁` and `ClubIsoHyp2`: two `ℵ₁`-dense non stationary Countryman
lines are isomorphic or reverse isomorphic. -/
theorem theorem_1_1_clubIso2 (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hCI : ClubIsoHyp2.{u}) {A C : Type u} [LinearOrder A] [LinearOrder C]
    (hA : IsCountryman A) (hAd : IsAleph1Dense A) (hAns : IsNonStationary A)
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C) :
    Nonempty (A ≃o C) ∨ Nonempty (A ≃o Cᵒᵈ) :=
  theorem_1_1 hMA (countrymanOrientation_of_ma_clubIso2 hMA hCI) hA hAd hAns hC hCd hCns

/-- Cross-check: the orientation lemma from `MA_ℵ₁` and `ClubIsoHyp` through `ClubIsoHyp2`. -/
theorem countrymanOrientation_of_ma_clubIso'
    (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) (hCI : ClubIsoHyp.{u}) :
    CountrymanOrientation.{u} :=
  countrymanOrientation_of_ma_clubIso2 hMA (clubIsoHyp2_of_clubIsoHyp hCI)

end Moore2009
