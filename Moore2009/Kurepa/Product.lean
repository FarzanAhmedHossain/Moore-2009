/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.Kurepa.Family
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.CohTree.Aronszajn

/-!
# Kurepa trees of sequences give large almost disjoint families of subtrees

Moore 2009, §6. Let `K ⊆ β^{<ω₁}` be a downward closed tree with nonempty countable levels and let
`S ⊆ γ^{<ω₁}` be an A-tree. The level product `S ⊗ K ⊆ (γ × β)^{<ω₁}` (pairs of nodes of equal
length) is again an A-tree (`isATree_prodTree`), and every cofinal branch `b` of `K` gives the
subtree `S ⊗ b`; distinct branches give subtrees with countable intersection. With
`Moore2009.Kurepa.not_aleph_two_le_of_phiProp` this shows that the conclusion of Theorem 4.2
bounds the number of cofinal branches of `K` below `ℵ₂` (`not_aleph_two_le_mk_isCofinalBranch`),
taking for `S` the coherent A-tree `Univ.cohTree` of the MR package.
-/

@[expose] public section

universe u

namespace Moore2009.Kurepa

open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
open Cardinal Set

/-! ### Mapping and zipping nodes -/

/-- Apply `f` to every entry of a node. -/
def nodeMap {β β' : Type} (f : β → β') (s : Node.{u} β) : Node.{u} β' :=
  ⟨s.len, fun i ↦ f (s.val i)⟩

/-- Pair two nodes of the same length entrywise. -/
def nodeZip {γ β : Type} (s : Node.{u} γ) (k : Node.{u} β) (h : s.len = k.len) :
    Node.{u} (γ × β) :=
  ⟨s.len, fun i ↦ (s.val i, k.val ⟨i.1, h ▸ i.2⟩)⟩

section Map

variable {β β' γ : Type}

@[simp] theorem len_nodeMap (f : β → β') (s : Node.{u} β) : (nodeMap f s).len = s.len := rfl

theorem nodeMap_mono (f : β → β') {s t : Node.{u} β} (h : s ≤ t) : nodeMap f s ≤ nodeMap f t :=
  ⟨h.1, fun i hi ↦ congrArg f (h.2 i hi)⟩

theorem nodeMap_trunc (f : β → β') (s : Node.{u} β) (ν : Omega1.{u}) :
    nodeMap f (s.trunc ν) = (nodeMap f s).trunc ν := by
  refine Node.eq_of_le_of_len_eq (nodeMap_mono f (Node.trunc_le s ν)) (Node.trunc_le _ ν) ?_
  rw [len_nodeMap, Node.len_trunc, Node.len_trunc, len_nodeMap]

@[simp] theorem nodeMap_fst_nodeZip (s : Node.{u} γ) (k : Node.{u} β) (h : s.len = k.len) :
    nodeMap Prod.fst (nodeZip s k h) = s := rfl

@[simp] theorem nodeMap_snd_nodeZip (s : Node.{u} γ) (k : Node.{u} β) (h : s.len = k.len) :
    nodeMap Prod.snd (nodeZip s k h) = k :=
  Order.EndExtensionTree.ext h fun _ _ ↦ rfl

@[simp] theorem len_nodeZip (s : Node.{u} γ) (k : Node.{u} β) (h : s.len = k.len) :
    (nodeZip s k h).len = s.len := rfl

theorem nodeMap_fst_snd_injective :
    Function.Injective fun x : Node.{u} (γ × β) ↦ (nodeMap Prod.fst x, nodeMap Prod.snd x) := by
  intro x y hxy
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨h1, h2⟩ := hxy
  obtain ⟨hl, hv1⟩ := Order.EndExtensionTree.ext_iff.mp h1
  obtain ⟨_, hv2⟩ := Order.EndExtensionTree.ext_iff.mp h2
  exact Order.EndExtensionTree.ext hl fun i hi ↦ Prod.ext (hv1 i hi) (hv2 i hi)

end Map

/-! ### Cofinal branches -/

section Branch

variable {β : Type}

/-- Two nodes of a chain with the same length are equal. -/
theorem eq_of_mem_chain {b : Set (Node.{u} β)} (hb : IsChain (· ≤ ·) b) {s t : Node.{u} β}
    (hs : s ∈ b) (ht : t ∈ b) (h : s.len = t.len) : s = t := by
  by_contra hne
  rcases hb hs ht hne with hst | hts
  · exact hne (Node.eq_of_le_of_len_eq hst le_rfl h)
  · exact hne (Node.eq_of_le_of_len_eq le_rfl hts h)

/-- A cofinal branch is downward closed. -/
theorem isCofinalBranch_mem_of_le {K b : Set (Node.{u} β)} (hb : IsCofinalBranch K b)
    {s t : Node.{u} β} (ht : t ∈ b) (hst : s ≤ t) : s ∈ b := by
  obtain ⟨m, hm, hml⟩ := hb.2.2 s.len
  by_cases hmt : m = t
  · subst hmt
    rwa [Node.eq_of_le_of_len_eq hst le_rfl hml.symm]
  rcases hb.2.1 hm ht hmt with h | h
  · rwa [← Node.eq_of_le_of_len_eq h hst hml]
  · rwa [← Node.eq_of_le_of_len_eq le_rfl (hst.trans h) hml]

/-- Distinct cofinal branches: some node of the first is not in the second. -/
theorem isCofinalBranch_exists_not_mem {K b b' : Set (Node.{u} β)} (hb : IsCofinalBranch K b)
    (hb' : IsCofinalBranch K b') (hne : b ≠ b') : ∃ k ∈ b, k ∉ b' := by
  by_contra hcon
  push Not at hcon
  refine hne (Subset.antisymm hcon fun k' hk' ↦ ?_)
  obtain ⟨k, hk, hkl⟩ := hb.2.2 k'.len
  rwa [eq_of_mem_chain hb'.2.1 (hcon k hk) hk' hkl] at hk

end Branch

/-! ### The level product -/

section Product

variable {γ β : Type}

/-- The level product `S ⊗ K`: nodes of `(γ × β)^{<ω₁}` whose coordinates lie in `S` and `K`. -/
def prodTree (S : Set (Node.{u} γ)) (K : Set (Node.{u} β)) : Set (Node.{u} (γ × β)) :=
  {x | nodeMap Prod.fst x ∈ S ∧ nodeMap Prod.snd x ∈ K}

/-- `S ⊗ b` for a set `b` of nodes of `K` (a cofinal branch). -/
def prodBranch (S : Set (Node.{u} γ)) (b : Set (Node.{u} β)) : Set (Node.{u} (γ × β)) :=
  {x | nodeMap Prod.fst x ∈ S ∧ nodeMap Prod.snd x ∈ b}

theorem countable_level_prodTree {S : Set (Node.{u} γ)} {K : Set (Node.{u} β)}
    (hS : ∀ α, (level S α).Countable) (hK : ∀ α, (level K α).Countable) (α : Omega1.{u}) :
    (level (prodTree S K) α).Countable := by
  refine (((hS α).prod (hK α)).preimage nodeMap_fst_snd_injective).mono ?_
  rintro x ⟨⟨h1, h2⟩, hl⟩
  exact ⟨⟨h1, hl⟩, ⟨h2, hl⟩⟩

theorem not_countable_of_forall_len {X : Set (Node.{u} β)} (h : ∀ α, ∃ x ∈ X, x.len = α) :
    ¬ X.Countable := by
  intro hX
  refine Omega1.not_countable_univ ((hX.image fun x ↦ x.len).mono ?_)
  intro α _
  obtain ⟨x, hx, rfl⟩ := h α
  exact mem_image_of_mem _ hx

/-- The level product of an A-tree with a lower set with countable levels is an A-tree. -/
theorem isATree_prodTree {S : Set (Node.{u} γ)} {K : Set (Node.{u} β)} (hS : IsATree S)
    (hKl : IsLowerSet K) (hK : ∀ α, (level K α).Nonempty ∧ (level K α).Countable) :
    IsATree (prodTree S K) := by
  refine isATree_iff.mpr ⟨?_, ?_, countable_level_prodTree hS.countable_level
    fun α ↦ (hK α).2, ?_⟩
  · intro x y hyx hx
    exact ⟨hS.isLowerSet (nodeMap_mono _ hyx) hx.1, hKl (nodeMap_mono _ hyx) hx.2⟩
  · refine not_countable_of_forall_len fun α ↦ ?_
    obtain ⟨s, hs, hsl⟩ := hS.nonempty_level α
    obtain ⟨k, hk, hkl⟩ := (hK α).1
    exact ⟨nodeZip s k (hsl.trans hkl.symm), ⟨by simpa using hs, by simpa using hk⟩, hsl⟩
  · rintro ⟨b, hbT, hb, hcof⟩
    refine hS.not_exists_isCofinalBranch ⟨nodeMap Prod.fst '' b, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (hbT hx).1
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      have hxy : x ≠ y := fun h ↦ hne (h ▸ rfl)
      exact (hb hx hy hxy).imp (nodeMap_mono _) (nodeMap_mono _)
    · intro α
      obtain ⟨x, hx, hxl⟩ := hcof α
      exact ⟨_, mem_image_of_mem _ hx, hxl⟩

variable {S : Set (Node.{u} γ)} {K : Set (Node.{u} β)}

theorem isSubtree_prodBranch (hS : IsATree S) {b : Set (Node.{u} β)} (hb : IsCofinalBranch K b) :
    IsSubtree (prodTree S K) (prodBranch S b) := by
  refine ⟨fun x hx ↦ ⟨hx.1, hb.1 hx.2⟩, ?_, ?_⟩
  · intro x y hyx hx
    exact ⟨hS.isLowerSet (nodeMap_mono _ hyx) hx.1,
      isCofinalBranch_mem_of_le hb hx.2 (nodeMap_mono _ hyx)⟩
  · refine not_countable_of_forall_len fun α ↦ ?_
    obtain ⟨s, hs, hsl⟩ := hS.nonempty_level α
    obtain ⟨k, hk, hkl⟩ := hb.2.2 α
    exact ⟨nodeZip s k (hsl.trans hkl.symm), ⟨by simpa using hs, by simpa using hk⟩, hsl⟩

theorem countable_prodBranch_inter (hS : IsATree S)
    (hK : ∀ α, (level K α).Countable) {b b' : Set (Node.{u} β)} (hb : IsCofinalBranch K b)
    (hb' : IsCofinalBranch K b') (hne : b ≠ b') :
    (prodBranch S b ∩ prodBranch S b').Countable := by
  obtain ⟨k, hk, hk'⟩ := isCofinalBranch_exists_not_mem hb hb' hne
  refine (countable_setOf_len_lt (countable_level_prodTree hS.countable_level hK) k.len).mono ?_
  rintro x ⟨hx, hx'⟩
  refine ⟨⟨hx.1, hb.1 hx.2⟩, ?_⟩
  by_contra hle
  push Not at hle
  set y := nodeMap Prod.snd x
  have hy : y.trunc k.len ∈ b := isCofinalBranch_mem_of_le hb hx.2 (Node.trunc_le _ _)
  have hy' : y.trunc k.len ∈ b' := isCofinalBranch_mem_of_le hb' hx'.2 (Node.trunc_le _ _)
  have hlen : (y.trunc k.len).len = k.len := Node.len_trunc_of_le hle
  rw [eq_of_mem_chain hb.2.1 hy hk hlen] at hy'
  exact hk' hy'

end Product

/-- **Kurepa trees of sequences.** If the conclusion of Theorem 4.2 holds for all A-trees with
countable alphabet, then every downward closed `K ⊆ β^{<ω₁}` (`β` countable) with nonempty
countable levels has fewer than `ℵ₂` cofinal branches. -/
theorem not_aleph_two_le_mk_isCofinalBranch
    (hΦ : ∀ (γ : Type) [Countable γ] (T : Set (Node.{u} γ)), IsATree T →
      ∀ F : Set (Set (Node.{u} γ)), (∀ U ∈ F, IsSubtree T U) → PhiProp T F)
    {β : Type} [Countable β] {K : Set (Node.{u} β)} (hKl : IsLowerSet K)
    (hK : ∀ α, (level K α).Nonempty ∧ (level K α).Countable) :
    ¬ Cardinal.aleph 2 ≤ #{b : Set (Node.{u} β) // IsCofinalBranch K b} := by
  have hS : IsATree (cohTree.{u}) := isATree_cohTree
  have hP := isATree_prodTree hS hKl hK
  have hcount : ∀ α, (level K α).Countable := fun α ↦ (hK α).2
  refine not_aleph_two_le_of_phiProp hP (hΦ (Bool × β) _ hP)
    (fun b ↦ prodBranch cohTree.{u} b.1) (fun b ↦ isSubtree_prodBranch hS b.2) ?_ ?_
  · intro b b' hbb'
    by_contra hne
    have hne' : b.1 ≠ b'.1 := fun h ↦ hne (Subtype.ext h)
    have hc := countable_prodBranch_inter hS hcount b.2 b'.2 hne'
    simp only at hbb'
    rw [hbb', inter_self] at hc
    exact (isSubtree_prodBranch hS b'.2).2.2 hc
  · intro b b' hne
    exact countable_prodBranch_inter hS hcount b.2 b'.2 fun h ↦ hne (Subtype.ext h)

end Moore2009.Kurepa
