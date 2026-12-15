/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import ChallengeDeps
public import PaperLib.SetTheory.IteratedProperForcing.ProperForcingAxiom
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.Topology.Order.SuslinLine.Defs
public import Moore2009.ClubIso.Abstract
public import Moore2009.NoKurepa
public import Moore2009.NoSouslin
public import Moore2009.Thm11

/-!
# Bridges between the challenge definitions and the library definitions

Untrusted. For each definition of `ChallengeDeps.lean` (namespace `UniversalAronszajn`), this
module proves that it agrees with the PaperLib, Martinez-Ranero package or `Moore2009` definition
it mirrors:

* the forcing axioms, in both directions: `UniversalAronszajn.IsProper P ↔ Forcing.IsProper P`,
  `UniversalAronszajn.ProperForcingAxiomAt κ ↔ Forcing.ProperForcingAxiomAt κ` and
  `UniversalAronszajn.MartinsAxiom κ ↔ Cardinal.MartinsAxiom κ` (the countable subsets of PaperLib
  and of `ChallengeDeps` are two copies of the same structure; clubs are transported along the
  evident bijection). `Solution.lean` uses the forward directions; the converses are used in
  `NonVacuity.lean`;
* lines (`IsAronszajnLine`, `IsCountryman`, `IsAleph1Dense`, `IsNonStationary`), trees
  (`IsSetTheoreticTree`, `treeHeight`, `treeLevel`, `IsOmega1Tree`, `IsAronszajnTree`,
  `ClubIsomorphic`, `IsKurepaTree`) and Souslin suborders: definitional equalities;
* `IsNormalTree` (a structure, re-wrapped field by field) and hence `StdClubIsoHyp`.
-/

@[expose] public section

universe u v

namespace UniversalAronszajn.Bridge

/-! ## Countable subsets and clubs -/

/-- The two copies of `[X]^{≤ω}` are in bijection. -/
def csEquiv (X : Type u) : UniversalAronszajn.CountableSubset X ≃ Set.CountableSubset X where
  toFun a := ⟨a.carrier, a.countable'⟩
  invFun a := ⟨a.carrier, a.countable'⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A PaperLib club pulls back to a club of `ChallengeDeps`. -/
theorem isClub_preimage {X : Type u} {𝒞 : Set (Set.CountableSubset X)}
    (h : Set.CountableSubset.IsClub 𝒞) :
    UniversalAronszajn.CountableSubset.IsClub (csEquiv X ⁻¹' 𝒞) := by
  refine ⟨fun f hf hmem ↦ ?_, fun a ↦ ?_⟩
  · exact h.1 (fun n ↦ csEquiv X (f n)) (fun m n hmn ↦ hf hmn) hmem
  · obtain ⟨b, hb, hab⟩ := h.2 (csEquiv X a)
    exact ⟨(csEquiv X).symm b, by simpa using hb, hab⟩

/-- A club of `ChallengeDeps` pulls back to a PaperLib club. -/
theorem isClub_preimage_symm {X : Type u} {𝒞 : Set (UniversalAronszajn.CountableSubset X)}
    (h : UniversalAronszajn.CountableSubset.IsClub 𝒞) :
    Set.CountableSubset.IsClub ((csEquiv X).symm ⁻¹' 𝒞) := by
  refine ⟨fun f hf hmem ↦ ?_, fun a ↦ ?_⟩
  · exact h.1 (fun n ↦ (csEquiv X).symm (f n)) (fun m n hmn ↦ hf hmn) hmem
  · obtain ⟨b, hb, hab⟩ := h.2 ((csEquiv X).symm a)
    exact ⟨csEquiv X b, by simpa using hb, hab⟩

/-- Properness in the sense of PaperLib implies properness in the sense of `ChallengeDeps`. -/
theorem isProper_of_forcing (P : Type u) [Preorder P] [hP : Forcing.IsProper P] :
    UniversalAronszajn.IsProper P := by
  refine ⟨fun I D hD hDl ↦ ?_⟩
  obtain ⟨𝒞, h𝒞, hmaster⟩ := hP.exists_club_master I D hD hDl
  exact ⟨csEquiv (I ⊕ P) ⁻¹' 𝒞, isClub_preimage h𝒞, fun Z hZ p hp ↦ hmaster _ hZ p hp⟩

/-- Properness in the sense of `ChallengeDeps` implies properness in the sense of PaperLib. -/
theorem forcing_isProper_of_isProper (P : Type u) [Preorder P]
    [hP : UniversalAronszajn.IsProper P] :
    Forcing.IsProper P := by
  refine ⟨fun I D hD hDl ↦ ?_⟩
  obtain ⟨𝒞, h𝒞, hmaster⟩ := hP.exists_club_master I D hD hDl
  exact ⟨(csEquiv (I ⊕ P)).symm ⁻¹' 𝒞, isClub_preimage_symm h𝒞,
    fun Z hZ p hp ↦ hmaster _ hZ p hp⟩

/-- The two properness notions agree. -/
theorem isProper_iff (P : Type u) [Preorder P] :
    UniversalAronszajn.IsProper P ↔ Forcing.IsProper P :=
  ⟨fun _ ↦ forcing_isProper_of_isProper P, fun _ ↦ isProper_of_forcing P⟩

/-- `PFA(κ)` in the sense of `ChallengeDeps` is equivalent to PaperLib's `PFA(κ)`. -/
theorem properForcingAxiomAt_iff (κ : Cardinal.{u}) :
    UniversalAronszajn.ProperForcingAxiomAt κ ↔ Forcing.ProperForcingAxiomAt κ := by
  constructor
  · intro h P _ _ _ 𝒟 hD hcard
    have := isProper_of_forcing P
    exact h P 𝒟 hD hcard
  · intro h P _ _ _ 𝒟 hD hcard
    have := forcing_isProper_of_isProper P
    exact h P 𝒟 hD hcard

/-- `PFA` in the sense of `ChallengeDeps` is equivalent to PaperLib's `PFA`. -/
theorem properForcingAxiom_iff :
    UniversalAronszajn.ProperForcingAxiom.{u} ↔ Forcing.ProperForcingAxiom.{u} :=
  properForcingAxiomAt_iff _

/-- `PFA` in the sense of `ChallengeDeps` implies PaperLib's `PFA`. -/
theorem properForcingAxiom (h : UniversalAronszajn.ProperForcingAxiom.{u}) :
    Forcing.ProperForcingAxiom.{u} :=
  properForcingAxiom_iff.1 h

/-- `MA(κ)` in the sense of `ChallengeDeps` implies PaperLib's `MA(κ)`. -/
theorem martinsAxiom {κ : Cardinal.{u}} (h : UniversalAronszajn.MartinsAxiom κ) :
    Cardinal.MartinsAxiom κ := by
  rw [Cardinal.martinsAxiom_iff]
  intro P _ _ hccc 𝒟 hD hcard
  -- PaperLib's `MartinsAxiom.lean` does not expose its definitions, so we unfold them through
  -- their characterization lemmas.
  refine h P ⟨fun A hA ↦ hccc.1 (Order.isForcingAntichain_iff.mpr ?_)⟩ 𝒟
    (fun D hDm ↦ Order.isDenseSet_iff.mp (hD D hDm)) hcard
  exact hA.mono' fun p q hpq ↦ Order.incompatible_iff.mpr fun hc ↦ hpq (Order.compatible_iff.mp hc)

/-- PaperLib's `MA(κ)` implies `MA(κ)` in the sense of `ChallengeDeps`. -/
theorem martinsAxiom_of_cardinal {κ : Cardinal.{u}} (h : Cardinal.MartinsAxiom κ) :
    UniversalAronszajn.MartinsAxiom κ := by
  rw [Cardinal.martinsAxiom_iff] at h
  intro P _ _ hccc 𝒟 hD hcard
  have hc : Order.HasCountableChainCondition P := ⟨fun A hA ↦ by
    rw [Order.isForcingAntichain_iff] at hA
    exact hccc.countable_of_isForcingAntichain (hA.mono' fun p q hpq ↦ by
      rw [Order.incompatible_iff, Order.compatible_iff] at hpq
      exact hpq)⟩
  obtain ⟨G, hG⟩ := h P hc 𝒟 (fun D hDm ↦ Order.isDenseSet_iff.mpr (hD D hDm)) hcard
  exact ⟨G, hG⟩

/-- The two versions of `MA(κ)` are equivalent. -/
theorem martinsAxiom_iff (κ : Cardinal.{u}) :
    UniversalAronszajn.MartinsAxiom κ ↔ Cardinal.MartinsAxiom κ :=
  ⟨martinsAxiom, martinsAxiom_of_cardinal⟩

/-! ## Lines -/

/-- Aronszajn lines: the copy is PaperLib's definition. -/
theorem isAronszajnLine_iff (X : Type u) [LinearOrder X] :
    UniversalAronszajn.IsAronszajnLine X ↔ Order.IsAronszajnLine X := Iff.rfl

/-- Countryman lines: the copy is the package's definition. -/
theorem isCountryman_iff (C : Type u) [LinearOrder C] :
    UniversalAronszajn.IsCountryman C ↔
      Papers.martinez_ranero_wqo_aronszajn_lines_2011.IsCountryman C := Iff.rfl

/-- `ℵ₁`-density: the copy is the package's definition. -/
theorem isAleph1Dense_iff (L : Type u) [LinearOrder L] :
    UniversalAronszajn.IsAleph1Dense L ↔
      Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.IsAleph1Dense L := Iff.rfl

/-- Non-stationarity: the copy is the package's definition. -/
theorem isNonStationary_iff (L : Type u) [LinearOrder L] :
    UniversalAronszajn.IsNonStationary L ↔
      Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.IsNonStationary L := Iff.rfl

/-! ## Trees -/

section Trees

variable {T : Type u} [PartialOrder T]

/-- Set-theoretic trees: the copy is PaperLib's definition. -/
theorem isSetTheoreticTree_iff :
    UniversalAronszajn.IsSetTheoreticTree T ↔ Order.IsSetTheoreticTree T := Iff.rfl

/-- Heights of nodes: the copy is PaperLib's definition. -/
theorem treeHeight_eq (hT : UniversalAronszajn.IsSetTheoreticTree T) (t : T) :
    UniversalAronszajn.treeHeight hT t = Order.treeHeight hT t := rfl

/-- Levels: the copy is PaperLib's definition. -/
theorem treeLevel_eq (hT : UniversalAronszajn.IsSetTheoreticTree T) (α : Ordinal.{u}) :
    UniversalAronszajn.treeLevel hT α = Order.treeLevel hT α := rfl

/-- `κ`-trees: the copy is PaperLib's definition. -/
theorem isKappaTree_iff (κ : Cardinal.{u}) :
    UniversalAronszajn.IsKappaTree κ T ↔ Order.IsKappaTree κ T := Iff.rfl

/-- Chains: the copy is PaperLib's definition. -/
theorem isTreeChain_iff (C : Set T) : UniversalAronszajn.IsTreeChain C ↔ Order.IsTreeChain C :=
  Iff.rfl

/-- Cofinal branches: the copy is the `Moore2009` definition. -/
theorem isCofinalBranchOmega1_iff (hT : UniversalAronszajn.IsSetTheoreticTree T) (b : Set T) :
    UniversalAronszajn.IsCofinalBranchOmega1 hT b ↔ Moore2009.IsCofinalBranchOmega1 hT b :=
  Iff.rfl

/-- `ω₁`-trees: the copy is PaperLib's definition. -/
theorem isOmega1Tree_iff : UniversalAronszajn.IsOmega1Tree T ↔ Order.IsOmega1Tree T := Iff.rfl

/-- Aronszajn trees: the copy is the `Moore2009` definition. -/
theorem isAronszajnTree_iff :
    UniversalAronszajn.IsAronszajnTree T ↔ Moore2009.IsAronszajnTree T := Iff.rfl

/-- Normal trees: the two structures have the same fields. -/
theorem isNormalTree_iff : UniversalAronszajn.IsNormalTree T ↔ Moore2009.IsNormalTree T :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

/-- Club isomorphism: the copy is the `Moore2009` definition. -/
theorem clubIsomorphic_iff {T' : Type u} [PartialOrder T'] :
    UniversalAronszajn.ClubIsomorphic T T' ↔ Moore2009.ClubIsomorphic T T' := Iff.rfl

/-- Kurepa trees: the copy is the `Moore2009` definition. -/
theorem isKurepaTree_iff : UniversalAronszajn.IsKurepaTree T ↔ Moore2009.IsKurepaTree T :=
  Iff.rfl

end Trees

/-- "Any two normal Aronszajn trees are club isomorphic": the two versions agree. -/
theorem stdClubIsoHyp_iff : UniversalAronszajn.StdClubIsoHyp.{u} ↔ Moore2009.StdClubIsoHyp.{u} :=
  ⟨fun h T T' _ _ hA hN hA' hN' ↦
      h T T' hA (isNormalTree_iff.2 hN) hA' (isNormalTree_iff.2 hN'),
    fun h T T' _ _ hA hN hA' hN' ↦
      h T T' hA (isNormalTree_iff.1 hN) hA' (isNormalTree_iff.1 hN')⟩

/-! ## Souslin suborders -/

/-- Souslin lines: the copy is PaperLib's definition. -/
theorem isSuslinLine_iff (X : Type u) [LinearOrder X] [TopologicalSpace X] :
    UniversalAronszajn.IsSuslinLine X ↔ TopologicalSpace.IsSuslinLine X := Iff.rfl

/-- Souslin suborders: the copy is the `Moore2009` definition. -/
theorem hasSouslinSuborder_iff (L : Type u) [LinearOrder L] :
    UniversalAronszajn.HasSouslinSuborder L ↔ Moore2009.HasSouslinSuborder L := Iff.rfl

end UniversalAronszajn.Bridge
