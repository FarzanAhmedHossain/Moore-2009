/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.Kurepa.Normalize

/-!
# Normal Aronszajn trees and club isomorphism, abstractly

The textbook notions (see e.g. Jech, *Set Theory*, §9; Todorčević, *Partitioning pairs of
countable ordinals*; Moore–Todorčević, arXiv:2610.05574, §2), for an arbitrary partial order
`T : Type u`, reusing PaperLib's set-theoretic trees (`Order.IsSetTheoreticTree`: the
predecessors of every node are well ordered), heights (`Order.treeHeight`: the order type of the
predecessors) and `ω₁`-trees (`Order.IsOmega1Tree`:
every level below `ω₁` is nonempty and countable, level `ω₁` is empty).

* `Moore2009.restrictHeights hT C`: the restriction `T ↾ C` of a tree to the levels in
  `C ⊆ ω₁` (`ω₁` being `Omega1`, identified with the countable ordinals by
  `Moore2009.Kurepa.OmegaOneTree.ofΩ`).
* `Moore2009.IsAronszajnTree`: an `ω₁`-tree without uncountable chains (equivalently, without
  uncountable branches: a branch is a maximal chain, and every chain lies in one).
* Normality; conventions vary in the literature, so three are given:
  `Moore2009.IsNormalTree` (a root, extensions on every higher level, at least two immediate
  successors, Hausdorff at limit levels), `Moore2009.IsNormalTreeInf` (the same with infinitely
  many immediate successors), and `Moore2009.IsNormalTreeKMM` (Krueger–Martinez
  Mendoza, arXiv:2607.23757, §2: a root, incomparable elements above every element, Hausdorff,
  uncountably many elements above every element). `IsNormalTreeInf → IsNormalTree →
  IsNormalTreeKMM` (`IsNormalTreeInf.isNormalTree`, `IsNormalTree.isNormalTreeKMM`).
* `Moore2009.ClubIsomorphic T T'`: `T ↾ C ≃o T' ↾ C` for some club `C ⊆ ω₁`.
* The standard hypotheses "any two normal Aronszajn trees are club isomorphic"
  (`Moore2009.StdClubIsoHyp`, `…Inf`, `…KMM`) and Krueger–Martinez Mendoza's (2′) "any two normal
  Aronszajn trees contain normal downwards closed subtrees which are club isomorphic"
  (`Moore2009.StdClubIsoHyp2KMM` is (2′) verbatim, with all trees normal in their sense;
  `Moore2009.StdClubIsoHyp2` and `…Inf` take textbook resp. infinitely splitting normal input
  trees), with the implications between them.

The narrower the class of normal trees quantified over, the weaker the hypothesis. The bridges to
the trees of sequences used in the proof of Theorem 1.1 (`Moore2009/ClubIso/Std.lean`,
`Moore2009/ClubIso/WeakStd.lean`) start from the `…Inf` forms, which are implied by the others,
so they apply under every convention.
-/

@[expose] public section

universe u

namespace Moore2009

open Set Order Ordinal
open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
open Moore2009.Kurepa.OmegaOneTree (ofΩ ofΩ_lt H H_eq_iff)

/-! ### `ω₁` as the countable ordinals -/

theorem ofΩ_lt_omega1 (x : Omega1.{u}) : ofΩ x < ω₁ := by
  simpa [Cardinal.ord_aleph] using ofΩ_lt x

theorem ofΩ_lt_ofΩ {x y : Omega1.{u}} : ofΩ x < ofΩ y ↔ x < y :=
  (Subtype.coe_lt_coe).trans Ordinal.ToType.mk.symm.lt_iff_lt

theorem ofΩ_le_ofΩ {x y : Omega1.{u}} : ofΩ x ≤ ofΩ y ↔ x ≤ y := by
  simp only [← not_lt, ofΩ_lt_ofΩ]

theorem ofΩ_injective : Function.Injective (ofΩ : Omega1.{u} → Ordinal.{u}) :=
  fun _ _ h ↦ Ordinal.ToType.mk.symm.injective (Subtype.ext h)

/-- The point of `ω₁` with a given countable ordinal. -/
noncomputable def toΩ (α : Ordinal.{u}) (h : α < ω₁) : Omega1.{u} :=
  Ordinal.ToType.mk ⟨α, by rwa [Cardinal.ord_aleph]⟩

@[simp] theorem ofΩ_toΩ (α : Ordinal.{u}) (h : α < ω₁) : ofΩ (toΩ α h) = α := by
  simp [toΩ, ofΩ]

/-- The order type of `Iio x` in `ω₁` is the ordinal of `x`. -/
theorem typein_eq_ofΩ (x : Omega1.{u}) :
    Ordinal.typein (α := Omega1.{u}) (· < ·) x = ofΩ x := by
  let g : @PrincipalSeg Omega1.{u} Ordinal.{u} (· < ·) (· < ·) :=
    { toFun := ofΩ
      inj' := ofΩ_injective
      map_rel_iff' := ofΩ_lt_ofΩ
      top := (Cardinal.aleph.{u} 1).ord
      mem_range_iff_rel' := fun b ↦ by
        constructor
        · rintro ⟨y, rfl⟩
          exact ofΩ_lt y
        · intro hb
          exact ⟨Ordinal.ToType.mk ⟨b, hb⟩, by simp [ofΩ]⟩ }
  exact PrincipalSeg.eq (Ordinal.typein (· < ·)) g x

/-! ### Heights -/

section Heights

variable {T T' : Type u} [PartialOrder T] [PartialOrder T']

/-- A strictly monotone surjection from the predecessors of `t` onto `Iio x` computes the height
of `t`. -/
theorem treeHeight_eq_ofΩ (hT : IsSetTheoreticTree T) (t : T) (x : Omega1.{u})
    (f : Set.Iio t → Set.Iio x) (hf : ∀ a b : Set.Iio t, a.1 < b.1 → f a < f b)
    (hsurj : Function.Surjective f) : treeHeight hT t = ofΩ x := by
  have := hT t
  let g : (fun a b : Set.Iio t ↦ a.1 < b.1) ↪r ((· < ·) : Set.Iio x → Set.Iio x → Prop) :=
    RelEmbedding.ofMonotone f hf
  let φ := RelIso.ofSurjective g hsurj
  rw [treeHeight_eq_type, Ordinal.type_eq.mpr ⟨φ⟩, Ordinal.type_Iio_lt, typein_eq_ofΩ]

/-- Heights in a downward closed subset are heights in the tree. -/
theorem treeHeight_subtype_of_isLowerSet (hT : IsSetTheoreticTree T) {U : Set T}
    (hU : IsLowerSet U) (x : U) : treeHeight (hT.subtype U) x = treeHeight hT x.1 := by
  have := hT x.1
  have := hT.subtype U x
  rw [treeHeight_eq_type, treeHeight_eq_type]
  refine Ordinal.type_eq.mpr ⟨?_⟩
  exact
    { toFun := fun v ↦ ⟨v.1.1, v.2⟩
      invFun := fun w ↦ ⟨⟨w.1, hU (le_of_lt w.2) x.2⟩, w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }

/-- Below a node of limit height, every predecessor has a predecessor of `t` strictly above it. -/
theorem exists_between_of_isSuccLimit (hT : IsSetTheoreticTree T) {v t : T}
    (hl : IsSuccLimit (treeHeight hT t)) (hvt : v < t) : ∃ w, v < w ∧ w < t := by
  have h1 : succ (treeHeight hT v) < treeHeight hT t := hl.succ_lt (hT.treeHeight_lt_of_lt hvt)
  obtain ⟨w, hwt, hw⟩ := hT.exists_lt_treeHeight_eq h1
  rcases hT.comparable_of_le_common hvt.le hwt.le with hvw | hwv
  · refine ⟨w, lt_of_le_of_ne hvw fun h ↦ ?_, hwt⟩
    subst h
    exact (lt_succ (treeHeight hT v)).ne hw
  · have := hT.treeHeight_le_of_le hwv
    rw [hw] at this
    exact absurd this (not_le.mpr (lt_succ _))

end Heights

/-! ### Definitions -/

section Defs

variable {T T' : Type u} [PartialOrder T] [PartialOrder T']

/-- The restriction `T ↾ C` of a tree to the levels in `C ⊆ ω₁`: the nodes whose height lies in
`C`, with the order inherited from `T`. -/
def restrictHeights (hT : IsSetTheoreticTree T) (C : Set Omega1.{u}) : Set T :=
  {t | ∃ c ∈ C, treeHeight hT t = ofΩ c}

/-- An **Aronszajn tree**: an `ω₁`-tree (height `ω₁`, countable levels) without uncountable
chains. (Equivalently, without uncountable branches.) -/
def IsAronszajnTree (T : Type u) [PartialOrder T] : Prop :=
  IsOmega1Tree T ∧ ∀ c : Set T, IsTreeChain c → c.Countable

/-- A **normal** `ω₁`-tree (one common convention; others ask for infinitely many immediate
successors, `Moore2009.IsNormalTreeInf`, or are broader, `Moore2009.IsNormalTreeKMM`): it has a
root, every node has extensions on every higher level below `ω₁`, every node has at least two
immediate successors (`t ⋖ t'`: `t < t'` with nothing in between), and two nodes of the same
limit height with the same predecessors are equal. -/
structure IsNormalTree (T : Type u) [PartialOrder T] : Prop where
  isOmega1Tree : IsOmega1Tree T
  exists_root : ∃ r : T, ∀ t, r ≤ t
  exists_ext : ∀ (t : T) (α : Ordinal.{u}), treeHeight isOmega1Tree.isSetTheoreticTree t < α →
    α < ω₁ → ∃ t', t < t' ∧ treeHeight isOmega1Tree.isSetTheoreticTree t' = α
  two_le_succ : ∀ t : T, ∃ t₁ t₂, t₁ ≠ t₂ ∧ t ⋖ t₁ ∧ t ⋖ t₂
  hausdorff : ∀ s t : T, IsSuccLimit (treeHeight isOmega1Tree.isSetTheoreticTree s) →
    treeHeight isOmega1Tree.isSetTheoreticTree s = treeHeight isOmega1Tree.isSetTheoreticTree t →
    (∀ v, v < s ↔ v < t) → s = t

/-- A normal tree in which every node has infinitely many immediate successors (the convention
of some authors, e.g. in the theory of club isomorphisms of Aronszajn trees). -/
def IsNormalTreeInf (T : Type u) [PartialOrder T] : Prop :=
  IsNormalTree T ∧ ∀ t : T, {t' | t ⋖ t'}.Infinite

/-- A normal `ω₁`-tree in the sense of Krueger–Martinez Mendoza (arXiv:2607.23757, §2): it has a
root, every element has incomparable elements above it, it is Hausdorff, and every element has
uncountably many elements above it. -/
structure IsNormalTreeKMM (T : Type u) [PartialOrder T] : Prop where
  isOmega1Tree : IsOmega1Tree T
  exists_root : ∃ r : T, ∀ t, r ≤ t
  exists_incompatible : ∀ t : T, ∃ a b, t ≤ a ∧ t ≤ b ∧ IsTreeIncompatible a b
  hausdorff : ∀ s t : T, IsSuccLimit (treeHeight isOmega1Tree.isSetTheoreticTree s) →
    treeHeight isOmega1Tree.isSetTheoreticTree s = treeHeight isOmega1Tree.isSetTheoreticTree t →
    (∀ v, v < s ↔ v < t) → s = t
  not_countable_above : ∀ t : T, ¬ {t' | t ≤ t'}.Countable

/-- **Club isomorphism**: `T ↾ C` and `T' ↾ C` are order isomorphic for some club `C ⊆ ω₁`.
(Height preservation is not demanded; this only makes club isomorphism easier to have.) -/
def ClubIsomorphic (T T' : Type u) [PartialOrder T] [PartialOrder T'] : Prop :=
  ∃ (hT : IsSetTheoreticTree T) (hT' : IsSetTheoreticTree T') (C : Set Omega1.{u}),
    IsClub C ∧ Nonempty (restrictHeights hT C ≃o restrictHeights hT' C)

end Defs

/-! ### The standard hypotheses -/

/-- **Any two normal Aronszajn trees are club isomorphic** (textbook normality, at least two
immediate successors). This is consistent (Abraham–Shelah); PFA implies it
(`Moore2009.stdClubIsoHyp_of_pfa`, `Moore2009/ClubIso/StdPFA.lean`, with the variants
`stdClubIsoHypKMM_of_pfa`, `stdClubIsoHypInf_of_pfa` and the (2′) forms
`stdClubIsoHyp2_of_pfa`, `stdClubIsoHyp2KMM_of_pfa`, `stdClubIsoHyp2Inf_of_pfa`). Only trees
in `Type u` are quantified over; as every normal Aronszajn tree has size `ℵ₁` this is no
restriction. -/
def StdClubIsoHyp : Prop :=
  ∀ (T T' : Type u) [PartialOrder T] [PartialOrder T'], IsAronszajnTree T → IsNormalTree T →
    IsAronszajnTree T' → IsNormalTree T' → ClubIsomorphic T T'

/-- `StdClubIsoHyp` for infinitely splitting normal trees; the weakest form (the narrowest
class of trees). -/
def StdClubIsoHypInf : Prop :=
  ∀ (T T' : Type u) [PartialOrder T] [PartialOrder T'], IsAronszajnTree T → IsNormalTreeInf T →
    IsAronszajnTree T' → IsNormalTreeInf T' → ClubIsomorphic T T'

/-- `StdClubIsoHyp` for normal trees in the sense of Krueger–Martinez Mendoza; the strongest
form. -/
def StdClubIsoHypKMM : Prop :=
  ∀ (T T' : Type u) [PartialOrder T] [PartialOrder T'], IsAronszajnTree T → IsNormalTreeKMM T →
    IsAronszajnTree T' → IsNormalTreeKMM T' → ClubIsomorphic T T'

/-- **(2′)** of Krueger–Martinez Mendoza (arXiv:2607.23757, introduction), verbatim: any two normal
Aronszajn trees contain normal downwards closed subtrees which are club isomorphic; here all
trees are normal in their sense. (The subtrees are automatically Aronszajn and uncountable.) -/
def StdClubIsoHyp2KMM : Prop :=
  ∀ (T T' : Type u) [PartialOrder T] [PartialOrder T'], IsAronszajnTree T → IsNormalTreeKMM T →
    IsAronszajnTree T' → IsNormalTreeKMM T' →
      ∃ (U : Set T) (U' : Set T'), IsLowerSet U ∧ IsLowerSet U' ∧
        IsNormalTreeKMM U ∧ IsNormalTreeKMM U' ∧ ClubIsomorphic U U'

/-- (2′) for textbook normal trees; the subtrees are only asked to be normal in the broadest
sense (Krueger–Martinez Mendoza's). -/
def StdClubIsoHyp2 : Prop :=
  ∀ (T T' : Type u) [PartialOrder T] [PartialOrder T'], IsAronszajnTree T → IsNormalTree T →
    IsAronszajnTree T' → IsNormalTree T' →
      ∃ (U : Set T) (U' : Set T'), IsLowerSet U ∧ IsLowerSet U' ∧
        IsNormalTreeKMM U ∧ IsNormalTreeKMM U' ∧ ClubIsomorphic U U'

/-- (2′) in its weakest form: for infinitely splitting normal trees, with subtrees normal in the
broadest sense. Because the subtrees are only asked to be normal in the broadest sense
(Krueger–Martinez Mendoza's), it is implied by (2′) under each of the three conventions for
normality (`Moore2009.stdClubIsoHyp2_of_kmm`, `Moore2009.stdClubIsoHyp2Inf_of_std2`). -/
def StdClubIsoHyp2Inf : Prop :=
  ∀ (T T' : Type u) [PartialOrder T] [PartialOrder T'], IsAronszajnTree T → IsNormalTreeInf T →
    IsAronszajnTree T' → IsNormalTreeInf T' →
      ∃ (U : Set T) (U' : Set T'), IsLowerSet U ∧ IsLowerSet U' ∧
        IsNormalTreeKMM U ∧ IsNormalTreeKMM U' ∧ ClubIsomorphic U U'

/-! ### Comparing the conventions -/

section Compare

variable {T T' T₂ T₂' : Type u} [PartialOrder T] [PartialOrder T'] [PartialOrder T₂]
  [PartialOrder T₂']

theorem IsNormalTreeInf.isNormalTree (h : IsNormalTreeInf T) : IsNormalTree T := h.1

/-- In a normal tree, every node has uncountably many nodes above it. -/
theorem IsNormalTree.not_countable_above (hN : IsNormalTree T) (t : T) :
    ¬ {t' | t ≤ t'}.Countable := by
  intro hc
  set h := hN.isOmega1Tree
  have hIoi : (Ioi (H h t)).Countable := by
    refine (hc.image (H h)).mono fun x hx ↦ ?_
    have h1 : treeHeight h.isSetTheoreticTree t < ofΩ x := by
      rw [H_eq_iff.mp (rfl : H h t = H h t)]
      exact ofΩ_lt_ofΩ.mpr hx
    obtain ⟨t', htt', ht'⟩ := hN.exists_ext t (ofΩ x) h1 (ofΩ_lt_omega1 x)
    exact ⟨t', htt'.le, H_eq_iff.mpr ht'⟩
  apply Omega1.not_countable_univ
  rw [← Iic_union_Ioi (a := H h t)]
  exact (Omega1.countable_Iic _).union hIoi

/-- A textbook normal tree is normal in the sense of Krueger–Martinez Mendoza. -/
theorem IsNormalTree.isNormalTreeKMM (hN : IsNormalTree T) : IsNormalTreeKMM T where
  isOmega1Tree := hN.isOmega1Tree
  exists_root := hN.exists_root
  exists_incompatible t := by
    obtain ⟨t₁, t₂, hne, h₁, h₂⟩ := hN.two_le_succ t
    refine ⟨t₁, t₂, h₁.le, h₂.le, fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h.eq_or_lt with h | h
      · exact hne h
      · exact h₂.2 h₁.lt h
    · rcases h.eq_or_lt with h | h
      · exact hne h.symm
      · exact h₁.2 h₂.lt h
  hausdorff := hN.hausdorff
  not_countable_above := hN.not_countable_above

/-- Restriction to a set of levels commutes with order isomorphisms. -/
def restrictHeightsOrderIso (e : T ≃o T₂) (hT : IsSetTheoreticTree T)
    (hT₂ : IsSetTheoreticTree T₂) (C : Set Omega1.{u}) :
    restrictHeights hT C ≃o restrictHeights hT₂ C where
  toEquiv := e.toEquiv.subtypeEquiv fun t ↦ by
    change (∃ c ∈ C, _) ↔ (∃ c ∈ C, treeHeight hT₂ (e t) = ofΩ c)
    rw [treeHeight_orderIso_apply e hT hT₂ t]
  map_rel_iff' := e.le_iff_le

/-- Club isomorphism is invariant under order isomorphisms. -/
theorem ClubIsomorphic.of_orderIso (e : T ≃o T₂) (f : T' ≃o T₂') (h : ClubIsomorphic T T') :
    ClubIsomorphic T₂ T₂' := by
  obtain ⟨hT, hT', C, hC, ⟨φ⟩⟩ := h
  have hT₂ := (isSetTheoreticTree_iff_of_orderIso e).mp hT
  have hT₂' := (isSetTheoreticTree_iff_of_orderIso f).mp hT'
  exact ⟨hT₂, hT₂', C, hC, ⟨(restrictHeightsOrderIso e hT hT₂ C).symm.trans
    (φ.trans (restrictHeightsOrderIso f hT' hT₂' C))⟩⟩

/-- Normality (Krueger–Martinez Mendoza) is invariant under order isomorphisms. -/
theorem IsNormalTreeKMM.of_orderIso (e : T ≃o T₂) (hN : IsNormalTreeKMM T) :
    IsNormalTreeKMM T₂ where
  isOmega1Tree := (isKappaTree_iff_of_orderIso e).mp hN.isOmega1Tree
  exists_root := by
    obtain ⟨r, hr⟩ := hN.exists_root
    exact ⟨e r, fun t ↦ by simpa using e.monotone (hr (e.symm t))⟩
  exists_incompatible t := by
    obtain ⟨a, b, ha, hb, hab⟩ := hN.exists_incompatible (e.symm t)
    refine ⟨e a, e b, ?_, ?_, fun h ↦ hab.1 (e.le_iff_le.mp h), fun h ↦ hab.2 (e.le_iff_le.mp h)⟩
    · simpa using e.monotone ha
    · simpa using e.monotone hb
  hausdorff s t hl hst hpred := by
    have hT := hN.isOmega1Tree.isSetTheoreticTree
    have hT₂ := ((isKappaTree_iff_of_orderIso e).mp hN.isOmega1Tree).isSetTheoreticTree
    have key : ∀ x, treeHeight hT₂ x = treeHeight hT (e.symm x) := fun x ↦ by
      simpa using treeHeight_orderIso_apply e hT hT₂ (e.symm x)
    apply e.symm.injective
    refine hN.hausdorff _ _ ?_ ?_ fun v ↦ ?_
    · rw [← key]; exact hl
    · rw [← key, ← key]; exact hst
    · have := hpred (e v)
      rwa [← e.symm.lt_iff_lt, ← e.symm.lt_iff_lt, e.symm_apply_apply] at this
  not_countable_above t hc := hN.not_countable_above (e.symm t) <| by
    refine (hc.image e.symm).mono ?_
    intro x hx
    refine ⟨e x, ?_, by simp⟩
    simpa using e.monotone (show e.symm t ≤ x from hx)

/-- The whole tree is a normal downward closed subtree of itself. -/
theorem IsNormalTreeKMM.univ (hN : IsNormalTreeKMM T) : IsNormalTreeKMM (Set.univ : Set T) :=
  hN.of_orderIso (OrderIso.Set.univ).symm

theorem ClubIsomorphic.univ (h : ClubIsomorphic T T') :
    ClubIsomorphic (Set.univ : Set T) (Set.univ : Set T') :=
  h.of_orderIso (OrderIso.Set.univ).symm (OrderIso.Set.univ).symm

end Compare

/-- Asking for club isomorphism of more trees is stronger. -/
theorem stdClubIsoHyp_of_kmm (h : StdClubIsoHypKMM.{u}) : StdClubIsoHyp.{u} :=
  fun T T' _ _ hA hN hA' hN' ↦ h T T' hA hN.isNormalTreeKMM hA' hN'.isNormalTreeKMM

theorem stdClubIsoHypInf_of_std (h : StdClubIsoHyp.{u}) : StdClubIsoHypInf.{u} :=
  fun T T' _ _ hA hN hA' hN' ↦ h T T' hA hN.1 hA' hN'.1

theorem stdClubIsoHyp2_of_kmm (h : StdClubIsoHyp2KMM.{u}) : StdClubIsoHyp2.{u} :=
  fun T T' _ _ hA hN hA' hN' ↦ h T T' hA hN.isNormalTreeKMM hA' hN'.isNormalTreeKMM

theorem stdClubIsoHyp2Inf_of_std2 (h : StdClubIsoHyp2.{u}) : StdClubIsoHyp2Inf.{u} :=
  fun T T' _ _ hA hN hA' hN' ↦ h T T' hA hN.1 hA' hN'.1

/-- Each form of club isomorphism of normal trees implies the corresponding form of (2′) (take
the whole trees as subtrees). -/
theorem stdClubIsoHyp2KMM_of_kmm (h : StdClubIsoHypKMM.{u}) : StdClubIsoHyp2KMM.{u} :=
  fun T T' _ _ hA hN hA' hN' ↦ ⟨Set.univ, Set.univ, isLowerSet_univ, isLowerSet_univ, hN.univ,
    hN'.univ, (h T T' hA hN hA' hN').univ⟩

theorem stdClubIsoHyp2_of_std (h : StdClubIsoHyp.{u}) : StdClubIsoHyp2.{u} :=
  fun T T' _ _ hA hN hA' hN' ↦ ⟨Set.univ, Set.univ, isLowerSet_univ, isLowerSet_univ,
    hN.isNormalTreeKMM.univ, hN'.isNormalTreeKMM.univ, (h T T' hA hN hA' hN').univ⟩

theorem stdClubIsoHyp2Inf_of_stdInf (h : StdClubIsoHypInf.{u}) : StdClubIsoHyp2Inf.{u} :=
  fun T T' _ _ hA hN hA' hN' ↦ ⟨Set.univ, Set.univ, isLowerSet_univ, isLowerSet_univ,
    hN.1.isNormalTreeKMM.univ, hN'.1.isNormalTreeKMM.univ, (h T T' hA hN hA' hN').univ⟩

end Moore2009
