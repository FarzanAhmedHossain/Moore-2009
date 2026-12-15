/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.ClubIso.Std
public import Moore2009.ClubIso.Weak

/-!
# The abstract (2′) implies `ClubIsoHyp2`

Krueger–Martinez Mendoza's (2′) (arXiv:2607.23757, introduction), in its abstract form
`Moore2009.StdClubIsoHyp2Inf` (`Moore2009/ClubIso/Abstract.lean`), implies the form
`Moore2009.ClubIsoHyp2` used for Theorem 1.1 (`Moore2009/ClubIso/Weak.lean`).

Given normal downward closed subtrees `U ⊆ S ↾ E₀`, `U' ⊆ T ↾ E₀` with `U ↾ C ≃o U' ↾ C`, the
downward closures `S' = ↓U ⊆ S`, `T' = ↓U' ⊆ T` (`Moore2009.downSet`) are pruned Aronszajn trees
of sequences, and `S' ↾ e[C]` is `U ↾ C` for the enumeration `e` of `E₀`
(`Moore2009.downSetImageIso`), so `S' ↾ e[C] ≃o T' ↾ e[C]`.

## Main declarations

* `Moore2009.clubIsoHyp2_of_std2Inf`, `Moore2009.clubIsoHyp2_of_std2`,
  `Moore2009.clubIsoHyp2_of_std2KMM`: each abstract form of (2′) implies `ClubIsoHyp2`.
* `Moore2009.theorem_1_1_stdClubIso`, `Moore2009.theorem_1_1_stdClubIso2`: Theorem 1.1 from
  `MA_ℵ₁` and the textbook statement "any two normal Aronszajn trees are club isomorphic", resp.
  its weakening (2′) (the latter a strengthening made in this formalization).
-/

@[expose] public section

universe u

namespace Moore2009

open Set Order
open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

section DownSet

variable {β : Type} {S : Set (Node.{u} β)} {E₀ : Set Omega1.{u}} {U : Set (restrictClub S E₀)}

/-- The downward closure in `S` of a set `U` of nodes of `S ↾ E₀`. -/
def downSet (S : Set (Node.{u} β)) (E₀ : Set Omega1.{u}) (U : Set (restrictClub S E₀)) :
    Set (Node.{u} β) :=
  {t | t ∈ S ∧ ∃ u ∈ U, t ≤ u.1}

theorem downSet_subset : downSet S E₀ U ⊆ S := fun _ h ↦ h.1

theorem isLowerSet_downSet (hS : IsLowerSet S) : IsLowerSet (downSet S E₀ U) :=
  fun _ _ h ht ↦ ⟨hS h ht.1, let ⟨u, hu, hle⟩ := ht.2; ⟨u, hu, h.trans hle⟩⟩

theorem mem_downSet_iff (hU : IsLowerSet U) (s : restrictClub S E₀) :
    s.1 ∈ downSet S E₀ U ↔ s ∈ U :=
  ⟨fun ⟨_, u, hu, hle⟩ ↦ hU (show s ≤ u from hle) hu, fun h ↦ ⟨s.2.1, s, h, le_rfl⟩⟩

theorem not_countable_downSet (hU : ¬ U.Countable) : ¬ (downSet S E₀ U).Countable := fun hc ↦
  hU (MapsTo.countable_of_injOn (f := Subtype.val) (t := downSet S E₀ U)
    (fun u hu ↦ ⟨u.2.1, u, hu, le_rfl⟩)
    Subtype.val_injective.injOn hc)

/-- A normal subtree is uncountable. -/
theorem not_countable_of_isNormalTreeKMM (hUn : IsNormalTreeKMM U) : ¬ U.Countable := fun hc ↦
  (not_countable_iff.mpr hUn.isOmega1Tree.uncountable) (Set.countable_coe_iff.mpr hc)

/-- In a normal subtree, every element has uncountably many elements above it. -/
theorem not_countable_above_set (hUn : IsNormalTreeKMM U) :
    ∀ u ∈ U, ¬ {u' | u' ∈ U ∧ u ≤ u'}.Countable := fun u hu hc ↦
  hUn.not_countable_above ⟨u, hu⟩ (MapsTo.countable_of_injOn (f := Subtype.val)
    (s := {t' : U | ⟨u, hu⟩ ≤ t'}) (t := {u' | u' ∈ U ∧ u ≤ u'}) (fun x hx ↦ ⟨x.2, hx⟩)
    Subtype.val_injective.injOn hc)

theorem isATree_downSet (hN : IsNormalOn S E₀) (hU : ¬ U.Countable) :
    IsATree (downSet S E₀ U) :=
  isATree_of_subset hN.isATree downSet_subset (isLowerSet_downSet hN.isATree.isLowerSet)
    (not_countable_downSet hU)

theorem isPruned_downSet (hN : IsNormalOn S E₀)
    (hUa : ∀ u ∈ U, ¬ {u' | u' ∈ U ∧ u ≤ u'}.Countable) : IsPruned (downSet S E₀ U) := by
  intro t ht γ hγ
  obtain ⟨htS, u, hu, htu⟩ := ht
  have hcnt : {u' : restrictClub S E₀ | u'.1.len < γ}.Countable :=
    ((countable_setOf_len_lt hN.isATree.countable_level γ).preimage
      Subtype.val_injective).mono fun u' h ↦
        show u'.1 ∈ {t ∈ S | t.len < γ} from ⟨u'.2.1, h⟩
  have hns : ¬ ({u' | u' ∈ U ∧ u ≤ u'} ⊆ {u' : restrictClub S E₀ | u'.1.len < γ}) :=
    fun hsub ↦ hUa u hu (hcnt.mono hsub)
  obtain ⟨u', ⟨hu'U, huu'⟩, hu'γ⟩ := Set.not_subset.mp hns
  have hγ' : γ ≤ u'.1.len := not_lt.mp hu'γ
  exact ⟨u'.1.trunc γ, ⟨hN.isATree.trunc_mem u'.2.1 γ, u', hu'U, Node.trunc_le _ _⟩,
    ClubIso.Node.le_trunc_of_le (htu.trans (show u.1 ≤ u'.1 from huu')) hγ,
    Node.len_trunc_of_le hγ'⟩

theorem mem_restrictHeights_subtype (hN : IsNormalOn S E₀) (hU : IsLowerSet U)
    {C : Set Omega1.{u}} (x : U) :
    x ∈ restrictHeights ((isSetTheoreticTree_restrictClub S E₀).subtype U) C ↔
      (enumSet hN.isClub).symm ⟨x.1.1.len, x.1.2.2⟩ ∈ C := by
  rw [← mem_restrictHeights_restrictClub hN]
  simp only [restrictHeights, mem_ofPred_eq]
  exact exists_congr fun c ↦ and_congr_right fun _ ↦ by
    rw [treeHeight_subtype_of_isLowerSet _ hU]

/-- **Re-indexing for subtrees**: `↓U ↾ e[C]` is `U ↾ C`. -/
def downSetImageIso (hN : IsNormalOn S E₀) (hU : IsLowerSet U) (C : Set Omega1.{u}) :
    restrictClub (downSet S E₀ U) ((fun c ↦ (enumSet hN.isClub c : Omega1.{u})) '' C) ≃o
      restrictHeights ((isSetTheoreticTree_restrictClub S E₀).subtype U) C where
  toFun s := ⟨⟨⟨s.1, s.2.1.1, image_enumSet_subset hN.isClub C s.2.2⟩,
      (mem_downSet_iff hU ⟨s.1, s.2.1.1, image_enumSet_subset hN.isClub C s.2.2⟩).mp s.2.1⟩,
    (mem_restrictHeights_subtype hN hU _).mpr (by
      obtain ⟨c, hc, hce⟩ := s.2.2
      rwa [enumSet_symm_eq _ hce.symm])⟩
  invFun t := ⟨t.1.1.1, ⟨t.1.1.2.1, t.1.1, t.1.2, le_rfl⟩,
    ⟨_, (mem_restrictHeights_subtype hN hU _).mp t.2, by simp⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end DownSet

/-- **The abstract (2′) implies `ClubIsoHyp2`** (weakest form: infinitely splitting inputs,
subtrees normal in the broadest sense). -/
theorem clubIsoHyp2_of_std2Inf (h : StdClubIsoHyp2Inf.{u}) : ClubIsoHyp2.{u} := by
  intro S T E₀ hS hT
  obtain ⟨hA1, hA2⟩ := isNormalTreeInf_restrictClub hS
  obtain ⟨hB1, hB2⟩ := isNormalTreeInf_restrictClub hT
  obtain ⟨U, U', hUl, hU'l, hUn, hU'n, _hA, _hB, C, hC, ⟨φ⟩⟩ := h _ _ hA1 hA2 hB1 hB2
  exact ⟨downSet S E₀ U, downSet T E₀ U', downSet_subset, downSet_subset,
    isATree_downSet hS (not_countable_of_isNormalTreeKMM hUn),
    isPruned_downSet hS (not_countable_above_set hUn),
    isATree_downSet hT (not_countable_of_isNormalTreeKMM hU'n),
    isPruned_downSet hT (not_countable_above_set hU'n), _, isClub_image_enumSet hS.isClub hC,
    ⟨(downSetImageIso hS hUl C).trans (φ.trans (downSetImageIso hT hU'l C).symm)⟩⟩

/-- (2′) for textbook normal trees implies `ClubIsoHyp2`. -/
theorem clubIsoHyp2_of_std2 (h : StdClubIsoHyp2.{u}) : ClubIsoHyp2.{u} :=
  clubIsoHyp2_of_std2Inf (stdClubIsoHyp2Inf_of_std2 h)

/-- (2′) with normality in the sense of Krueger–Martinez Mendoza implies `ClubIsoHyp2`. -/
theorem clubIsoHyp2_of_std2KMM (h : StdClubIsoHyp2KMM.{u}) : ClubIsoHyp2.{u} :=
  clubIsoHyp2_of_std2 (stdClubIsoHyp2_of_kmm h)

/-- **Theorem 1.1** (Moore 2009) from `MA_ℵ₁` and the textbook statement "any two normal
Aronszajn trees are club isomorphic". -/
theorem theorem_1_1_stdClubIso (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hCI : StdClubIsoHyp.{u}) {A C : Type u} [LinearOrder A] [LinearOrder C]
    (hA : IsCountryman A) (hAd : IsAleph1Dense A) (hAns : IsNonStationary A)
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C) :
    Nonempty (A ≃o C) ∨ Nonempty (A ≃o Cᵒᵈ) :=
  theorem_1_1_clubIso hMA (clubIsoHyp_of_std hCI) hA hAd hAns hC hCd hCns

/-- **Theorem 1.1** from `MA_ℵ₁` and the abstract (2′) of Krueger–Martinez Mendoza (in its
weakest form). Using (2′) for Theorem 1.1 is a strengthening made in this formalization; it is not
stated in the literature. -/
theorem theorem_1_1_stdClubIso2 (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hCI : StdClubIsoHyp2Inf.{u}) {A C : Type u} [LinearOrder A] [LinearOrder C]
    (hA : IsCountryman A) (hAd : IsAleph1Dense A) (hAns : IsNonStationary A)
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C) :
    Nonempty (A ≃o C) ∨ Nonempty (A ≃o Cᵒᵈ) :=
  theorem_1_1_clubIso2 hMA (clubIsoHyp2_of_std2Inf hCI) hA hAd hAns hC hCd hCns

end Moore2009
