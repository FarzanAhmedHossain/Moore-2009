/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.ClubIso.Hyp
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Countryman
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.LineTree
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.TreeLex
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.MA

/-!
# Tree-monotone labellings

The orientation argument (`Moore2009/ClubIso/Main.lean`) compares two labellings of one tree of
sequences by linear orders.

* `Moore2009.Orient.clubSet U E`: the nodes of `U` whose length lies in `E`.
* `Moore2009.Orient.Agree κ1 κ2 s t`: the labellings `κ1`, `κ2` order `s`, `t` the same way.
* `Moore2009.Orient.MonoLabel R κ`: incomparable nodes of `R` get distinct labels, and the
  comparison of two incomparable nodes is inherited by all their extensions in `R`.
* `Moore2009.Orient.TreeRep C`: a Countryman line `C` is represented by a pruned Aronszajn tree
  `T ⊆ 2^{<ω₁}` with a tree-monotone labelling `T → C`, coming from the tree `T_C` of Moore §2
  (`Moore2009.Orient.exists_treeRep`): a node is labelled by a point of `C` above it, and the
  lexicographic order of `T_C` is the order of `C`.
-/

@[expose] public section

universe u

namespace Moore2009.Orient

open Set Order
open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

variable {β β' : Type}

/-- The nodes of `U` on the levels in `E` (as a set; `restrictClub U E` is its subtype). -/
abbrev clubSet (U : Set (Node.{u} β)) (E : Set Omega1.{u}) : Set (Node.{u} β) :=
  {s ∈ U | s.len ∈ E}

theorem clubSet_subset {U : Set (Node.{u} β)} {E : Set Omega1.{u}} : clubSet U E ⊆ U :=
  sep_subset _ _

theorem mem_clubSet {U : Set (Node.{u} β)} {E : Set Omega1.{u}} {s : Node.{u} β} :
    s ∈ clubSet U E ↔ s ∈ U ∧ s.len ∈ E :=
  Iff.rfl

/-- The labellings `κ1`, `κ2` order `s` and `t` the same way. -/
def Agree {L1 L2 : Type*} [LT L1] [LT L2] (κ1 : Node.{u} β → L1) (κ2 : Node.{u} β → L2)
    (s t : Node.{u} β) : Prop :=
  (κ1 s < κ1 t ↔ κ2 s < κ2 t)

theorem agree_refl {L1 L2 : Type*} [Preorder L1] [Preorder L2] (κ1 : Node.{u} β → L1)
    (κ2 : Node.{u} β → L2) (s : Node.{u} β) : Agree κ1 κ2 s s := by
  unfold Agree
  exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩

/-- A tree-monotone labelling of `R`: incomparable nodes get distinct labels, and the comparison
of two incomparable nodes is inherited by all their extensions in `R`. -/
structure MonoLabel {L : Type*} [LinearOrder L] (R : Set (Node.{u} β)) (κ : Node.{u} β → L) :
    Prop where
  /-- incomparable nodes get distinct labels -/
  ne : ∀ ⦃s t⦄, s ∈ R → t ∈ R → IsTreeIncompatible s t → κ s ≠ κ t
  /-- the comparison of incomparable nodes passes to their extensions -/
  lt_iff : ∀ ⦃s t s' t'⦄, s ∈ R → t ∈ R → s' ∈ R → t' ∈ R → IsTreeIncompatible s t →
    s ≤ s' → t ≤ t' → (κ s < κ t ↔ κ s' < κ t')

section Labels

variable {L L1 L2 : Type*} [LinearOrder L] [LinearOrder L1] [LinearOrder L2]

theorem MonoLabel.mono {R R' : Set (Node.{u} β)} {κ : Node.{u} β → L} (h : MonoLabel R κ)
    (hR : R' ⊆ R) : MonoLabel R' κ :=
  ⟨fun _ _ hs ht hst ↦ h.ne (hR hs) (hR ht) hst,
    fun _ _ _ _ hs ht hs' ht' hst hss' htt' ↦
      h.lt_iff (hR hs) (hR ht) (hR hs') (hR ht') hst hss' htt'⟩

/-- A tree-monotone labelling pulls back along a club isomorphism. -/
theorem MonoLabel.comp_isClubIso {S : Set (Node.{u} β)} {T : Set (Node.{u} β')}
    {E : Set Omega1.{u}} {F : Node.{u} β → Node.{u} β'} {κ : Node.{u} β' → L}
    (hκ : MonoLabel T κ) (hF : BasisN.IsClubIso S T E F) : MonoLabel (clubSet S E) (κ ∘ F) := by
  refine ⟨fun s t hs ht hst ↦ ?_, fun s t s' t' hs ht hs' ht' hst hss' htt' ↦ ?_⟩
  · exact hκ.ne (hF.mem s hs.1 hs.2) (hF.mem t ht.1 ht.2)
      ((hF.isTreeIncompatible_iff hs.1 hs.2 ht.1 ht.2).mp hst)
  · exact hκ.lt_iff (hF.mem s hs.1 hs.2) (hF.mem t ht.1 ht.2) (hF.mem s' hs'.1 hs'.2)
      (hF.mem t' ht'.1 ht'.2) ((hF.isTreeIncompatible_iff hs.1 hs.2 ht.1 ht.2).mp hst)
      ((hF.le_iff s hs.1 hs.2 s' hs'.1 hs'.2).mp hss')
      ((hF.le_iff t ht.1 ht.2 t' ht'.1 ht'.2).mp htt')

/-- Distinct nodes of the same length are incomparable. -/
theorem isTreeIncompatible_of_len_eq {s t : Node.{u} β} (hlen : s.len = t.len) (hne : s ≠ t) :
    IsTreeIncompatible s t :=
  ⟨fun h ↦ hne (ClubIso.Node.eq_of_le_of_len_eq' h hlen),
    fun h ↦ hne (ClubIso.Node.eq_of_le_of_len_eq' h hlen.symm).symm⟩

/-- Agreement of two tree-monotone labellings on incomparable nodes passes to extensions. -/
theorem agree_iff_of_le {R : Set (Node.{u} β)} {κ1 : Node.{u} β → L1} {κ2 : Node.{u} β → L2}
    (h1 : MonoLabel R κ1) (h2 : MonoLabel R κ2) {s t s' t' : Node.{u} β} (hs : s ∈ R)
    (ht : t ∈ R) (hs' : s' ∈ R) (ht' : t' ∈ R) (hst : IsTreeIncompatible s t) (hss' : s ≤ s')
    (htt' : t ≤ t') : Agree κ1 κ2 s t ↔ Agree κ1 κ2 s' t' := by
  unfold Agree
  rw [h1.lt_iff hs ht hs' ht' hst hss' htt', h2.lt_iff hs ht hs' ht' hst hss' htt']

theorem lt_iff_not_lt_of_ne {a b : L} (h : a ≠ b) : b < a ↔ ¬ a < b :=
  ⟨fun h' h'' ↦ lt_asymm h' h'', fun h' ↦ lt_of_le_of_ne (not_lt.mp h') h.symm⟩

/-- Agreement is symmetric on pairs with distinct labels. -/
theorem agree_comm {κ1 : Node.{u} β → L1} {κ2 : Node.{u} β → L2} {s t : Node.{u} β}
    (h1 : κ1 s ≠ κ1 t) (h2 : κ2 s ≠ κ2 t) : Agree κ1 κ2 s t ↔ Agree κ1 κ2 t s := by
  unfold Agree
  rw [lt_iff_not_lt_of_ne h1, lt_iff_not_lt_of_ne h2, not_iff_not]

/-- Disagreement means that the second labelling reverses the first. -/
theorem not_agree_iff {κ1 : Node.{u} β → L1} {κ2 : Node.{u} β → L2} {s t : Node.{u} β}
    (h2 : κ2 s ≠ κ2 t) : ¬ Agree κ1 κ2 s t ↔ (κ1 s < κ1 t ↔ κ2 t < κ2 s) := by
  unfold Agree
  rw [lt_iff_not_lt_of_ne h2]
  tauto

end Labels

/-- A **tree representation** of the line `C`: a pruned Aronszajn tree `T ⊆ 2^{<ω₁}` with a
tree-monotone labelling `ext : T → C`. -/
structure TreeRep (C : Type u) [LinearOrder C] where
  /-- the tree -/
  T : Set (Node.{u} Bool)
  /-- the labelling -/
  ext : Node.{u} Bool → C
  isATree : IsATree T
  isPruned : IsPruned T
  monoLabel : MonoLabel T ext

/-- Restrict a tree representation to a pruned Aronszajn subtree `S ⊆ T` (same labelling). -/
def TreeRep.restrict {C : Type u} [LinearOrder C] (R : TreeRep C) (S : Set (Node.{u} Bool))
    (hS : S ⊆ R.T) (hA : IsATree S) (hP : IsPruned S) : TreeRep C :=
  ⟨S, R.ext, hA, hP, R.monoLabel.mono hS⟩

/-- Every Countryman line has a tree representation: the pruned part of Moore's tree `T_C` of
the sequences of `C`, a node being labelled by a point of `C` whose node extends it. -/
theorem exists_treeRep {C : Type u} [LinearOrder C] (hC : IsCountryman C) :
    Nonempty (TreeRep C) := by
  classical
  obtain ⟨ι⟩ := Minimality.nonempty_equiv_omega1 hC.mk_eq_aleph_one
  obtain ⟨EC, -, -, hL, hmono⟩ := exists_lineTree ι hC.isAronszajnLine
  set node : C → Node.{u} Bool := fun x ↦ (lineNode ι EC x).node with hnode
  have hinj : Function.Injective node := toLexSet.node_injective.comp hmono.injective
  have hXL : range node ⊆ lineTree ι EC := by
    rintro _ ⟨x, rfl⟩
    exact (lineNode ι EC x).node_mem
  have hCu : Uncountable C := hC.uncountable
  have hXunc : ¬ (range node).Countable := by
    intro hc
    have := hc.to_subtype
    have hAc : Countable C := (Equiv.ofInjective _ hinj).injective.countable
    exact (not_countable_iff.mpr hCu) hAc
  have hCne : Nonempty C := inferInstance
  let ext : Node.{u} Bool → C := fun b ↦
    if h : ∃ x, b ≤ node x then Classical.choose h else Classical.arbitrary C
  set T := prunedPart (lineTree ι EC) (range node) with hT
  have hext : ∀ b ∈ T, b ≤ node (ext b) := by
    intro b hb
    have h : ∃ x, b ≤ node x := by
      obtain ⟨_, ⟨x, rfl⟩, hbx⟩ := nonempty_of_not_countable hb.2
      exact ⟨x, hbx⟩
    simp only [ext, h, ↓reduceDIte]
    exact Classical.choose_spec h
  have hlt : ∀ x y : C, x < y ↔ toEndExtensionLex (node x) < toEndExtensionLex (node y) :=
    fun x y ↦ hmono.lt_iff_lt.symm
  refine ⟨⟨T, ext, ClubIso.isATree_prunedPart hL hXL hXunc, ClubIso.isPruned_prunedPart hL hXL,
    ⟨fun s t hs ht hst heq ↦ ?_, fun s t s' t' hs ht hs' ht' hst hss' htt' ↦ ?_⟩⟩⟩
  · have h1 := hext s hs
    have h2 := hext t ht
    rw [heq] at h1
    rcases Node.le_total_of_le h1 h2 with h | h
    exacts [hst.1 h, hst.2 h]
  · rw [hlt, hlt, ← lex_lt_iff_of_incomparable hst (hext s hs) (hext t ht)]
    exact lex_lt_iff_of_incomparable hst (hss'.trans (hext s' hs')) (htt'.trans (hext t' ht'))

end Moore2009.Orient
