/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.DefsProps
public import PaperLib.SetTheory.Cardinal.EndExtensionTree

/-!
# Moore 2009, §6: the conclusion of Theorem 4.2 excludes Kurepa trees

J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131, §6: "The
conclusion of Theorem 4.2 implies that there are no Kurepa trees" (and hence has the consistency
strength of an inaccessible cardinal; that metamathematical part is not formalized).

The conclusion of Theorem 4.2 is the MR package's `Univ.PhiProp T F`, stated (like the rest of
§4 in the package) for Aronszajn trees of sequences `T ⊆ β^{<ω₁}`, `β` countable
(`Moore2009.Thm42Conclusion`, i.e. `Univ.PhiPFA` without its PFA antecedent).

* `Moore2009.IsKurepaNodeTree T`: a Kurepa tree of sequences, in the tree notion of the MR
  package: a downward closed `T ⊆ β^{<ω₁}` with nonempty countable levels (an `ω₁`-tree) having at
  least `ℵ₂` cofinal branches (`Univ.IsCofinalBranch`).
* `Moore2009.not_isKurepaNodeTree`: the conclusion of Theorem 4.2 excludes Kurepa trees of
  sequences with countable alphabet.
* `Moore2009.IsKurepaTree T`: an arbitrary Kurepa tree, as a partial order: an `ω₁`-tree
  (PaperLib's `Order.IsOmega1Tree`) with countable levels and at least `ℵ₂` cofinal branches. This
  is word for word PaperLib's `Order.IsKurepaTree` (module
  `PaperLib.SetTheory.Cardinal.KurepaTree`), restated here so as not to depend on that module.
* `Moore2009.not_isKurepaTree`: the conclusion of Theorem 4.2 excludes all Kurepa trees.
-/

@[expose] public section

universe u

namespace Moore2009

open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

/-- The conclusion of **Theorem 4.2** (Moore 2009, from [KLMV]), for all Aronszajn trees of
sequences with countable alphabet and all families of subtrees: `Univ.PhiPFA` without PFA. -/
def Thm42Conclusion : Prop :=
  ∀ (β : Type) [Countable β] (T : Set (Node.{u} β)), IsATree T →
    ∀ F : Set (Set (Node.{u} β)), (∀ U ∈ F, IsSubtree T U) → PhiProp T F

/-- A **Kurepa tree** of sequences: a downward closed `T ⊆ β^{<ω₁}` whose levels are nonempty and
countable (an `ω₁`-tree), with at least `ℵ₂` cofinal branches. -/
def IsKurepaNodeTree {β : Type} (T : Set (Node.{u} β)) : Prop :=
  IsLowerSet T ∧ (∀ α, (level T α).Nonempty ∧ (level T α).Countable) ∧
    Cardinal.aleph 2 ≤ Cardinal.mk {b : Set (Node.{u} β) // IsCofinalBranch T b}

/-- Moore 2009, §6 (ZFC): the conclusion of Theorem 4.2 implies that there are no Kurepa trees
(here: Kurepa trees of sequences with countable alphabet). -/
theorem not_isKurepaNodeTree (h : Thm42Conclusion.{u}) (β : Type) [Countable β]
    (T : Set (Node.{u} β)) : ¬ IsKurepaNodeTree T := by
  sorry

/-- A set `b` of nodes of the set-theoretic tree `T` is a **cofinal branch**: a chain meeting
every level `α < ω₁` (PaperLib's `Order.IsCofinalBranch hT ℵ₁`). -/
def IsCofinalBranchOmega1 {T : Type u} [PartialOrder T] (hT : Order.IsSetTheoreticTree T)
    (b : Set T) : Prop :=
  Order.IsTreeChain b ∧ ∀ α < (Cardinal.aleph 1).ord, (b ∩ Order.treeLevel hT α).Nonempty

/-- A **Kurepa tree**: an `ω₁`-tree whose levels are countable and which has at least `ℵ₂` cofinal
branches (PaperLib's `Order.IsKurepaTree`). -/
def IsKurepaTree (T : Type u) [PartialOrder T] : Prop :=
  ∃ h : Order.IsOmega1Tree T,
    (∀ α < (Cardinal.aleph 1).ord, Cardinal.mk (Order.treeLevel h.isSetTheoreticTree α) ≤
      Cardinal.aleph0) ∧
    Cardinal.aleph 2 ≤ Cardinal.mk {b : Set T // IsCofinalBranchOmega1 h.isSetTheoreticTree b}

/-- Moore 2009, §6 (ZFC): the conclusion of Theorem 4.2 implies that there are no Kurepa trees
(arbitrary Kurepa trees in `Type u`). -/
theorem not_isKurepaTree (h : Thm42Conclusion.{u}) (T : Type u) [PartialOrder T] :
    ¬ IsKurepaTree T := by
  sorry

end Moore2009
