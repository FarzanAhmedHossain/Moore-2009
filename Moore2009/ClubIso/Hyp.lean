/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso.Main
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso.Splitting
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN.Basic
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN.TheoremN
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.CohTree.Aronszajn

/-!
# Normal Aronszajn trees of sequences

The trees quantified over by the club isomorphism hypothesis `Moore2009.ClubIsoHyp`
(`Moore2009/ClubIso/Main.lean`).

* `Moore2009.IsNormalOn S E₀`: for a tree `S ⊆ β^{<ω₁}` of sequences and a club `E₀ ∋ 0`, the
  restriction `S ↾ E₀` (the nodes whose length lies in `E₀`, with the end-extension order) is a
  normal Aronszajn tree whose `α`-th level is level `e(α)` of `S`, for `e` the increasing
  enumeration of `E₀`. The clauses of normality that are not fields are proved:
  unique root (`IsNormalOn.eq_bot_of_len_eq_bot`), Hausdorff at limit levels
  (`IsNormalOn.hausdorff`), every level nonempty (`IsNormalOn.nonempty_level`), at least two
  immediate successors (`IsNormalOn.two_le_succ`), and the predecessors of a node are its
  restrictions to the earlier levels of `E₀` (`IsNormalOn.pred_eq`).
* `Moore2009.exists_isNormalOn₂`: two pruned Aronszajn trees of sequences are normal on a common
  club (the splitting club of the MR package).
* `Moore2009.len_eq_of_orderIso`: an order isomorphism between `S ↾ E` and `T ↾ E`, for lower sets
  `S`, `T`, preserves lengths.
-/

@[expose] public section

universe u

namespace Moore2009

open Set Order
open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

variable {β β' : Type}

/-- `S ↾ E₀` is a normal Aronszajn tree, its `α`-th level being level `e(α)` of `S` for the
increasing enumeration `e` of the club `E₀`:
`S` is an Aronszajn tree of sequences (a lower set, uncountable, with countable levels and no
uncountable chain), pruned (every node has extensions on every higher level), `0 ∈ E₀` (the root
level of `S ↾ E₀` is the root of `S`), and every node of `S ↾ E₀` has infinitely many immediate
successors in `S ↾ E₀`, i.e. extensions in `S` of length the next point of `E₀`. Uniqueness of the
root and the Hausdorff property at limit levels hold automatically for trees of sequences
(`IsNormalOn.eq_bot_of_len_eq_bot`, `IsNormalOn.hausdorff`). -/
structure IsNormalOn (S : Set (Node.{u} β)) (E₀ : Set Omega1.{u}) : Prop where
  /-- `S` is an Aronszajn tree of sequences. -/
  isATree : IsATree S
  /-- every node of `S` has extensions in `S` on every higher level. -/
  isPruned : IsPruned S
  /-- the levels form a club. -/
  isClub : IsClub E₀
  /-- the root level of `S ↾ E₀` is level `0` of `S`. -/
  bot_mem : (⊥ : Omega1.{u}) ∈ E₀
  /-- every node of `S ↾ E₀` has infinitely many immediate successors in `S ↾ E₀`. -/
  infinite_succ : ∀ s ∈ S, s.len ∈ E₀ →
    {t | t ∈ S ∧ s ≤ t ∧ t.len = nextE E₀ s.len}.Infinite

namespace IsNormalOn

variable {S : Set (Node.{u} β)} {E₀ : Set Omega1.{u}}

/-- Unique root: the only node of length `0` is the empty sequence. -/
theorem eq_bot_of_len_eq_bot (_hN : IsNormalOn S E₀) {s : Node.{u} β} (h : s.len = ⊥) :
    s = ⊥ :=
  BasisN.eq_bot_of_len_eq_bot h

/-- The root lies in `S ↾ E₀`. -/
theorem bot_mem_tree (hN : IsNormalOn S E₀) : (⊥ : Node.{u} β) ∈ S :=
  ClubIso.IsATree.bot_mem hN.isATree

/-- Hausdorff at limit levels of `S ↾ E₀` (the levels in `acc E₀`): two nodes of the same such
length with the same predecessors in `S ↾ E₀` are equal. -/
theorem hausdorff (_hN : IsNormalOn S E₀) {s t : Node.{u} β} (hlen : s.len = t.len)
    (hacc : s.len ∈ acc E₀) (h : ∀ γ ∈ E₀, γ < s.len → s.trunc γ = t.trunc γ) : s = t := by
  refine ClubIso.Node.eq_of_forall_mem_trunc_eq hlen (isSuccLimit_of_mem_acc hacc) fun η hη ↦ ?_
  obtain ⟨ξ, hξE, hηξ, hξs⟩ := (mem_acc.mp hacc).2 η hη
  exact ⟨ξ, hηξ.le, hξs, h ξ hξE hξs⟩

/-- Every level of `S ↾ E₀` is nonempty: `S ↾ E₀` has height `ω₁`. -/
theorem nonempty_level (hN : IsNormalOn S E₀) (γ : Omega1.{u}) (_hγ : γ ∈ E₀) :
    (level S γ).Nonempty :=
  hN.isATree.nonempty_level γ

/-- Every node of `S ↾ E₀` has at least two immediate successors in `S ↾ E₀`. -/
theorem two_le_succ (hN : IsNormalOn S E₀) {s : Node.{u} β} (hs : s ∈ S) (hE : s.len ∈ E₀) :
    ∃ t₁ t₂, t₁ ≠ t₂ ∧ (t₁ ∈ S ∧ s ≤ t₁ ∧ t₁.len = nextE E₀ s.len) ∧
      (t₂ ∈ S ∧ s ≤ t₂ ∧ t₂.len = nextE E₀ s.len) := by
  obtain ⟨t₁, h₁, t₂, h₂, hne⟩ := (hN.infinite_succ s hs hE).nontrivial
  exact ⟨t₁, t₂, hne, h₁, h₂⟩

/-- The immediate successor level of a node of `S ↾ E₀` lies in `E₀` and above it. -/
theorem nextE_mem_lt (hN : IsNormalOn S E₀) (γ : Omega1.{u}) :
    nextE E₀ γ ∈ E₀ ∧ γ < nextE E₀ γ :=
  ⟨nextE_mem hN.isClub.isCofinal γ, lt_nextE hN.isClub.isCofinal γ⟩

/-- The predecessors of `s` in `S ↾ E₀` are its restrictions to the points of `E₀` below its
length; so the height of `s` in `S ↾ E₀` is the order type of `E₀ ∩ len s`. -/
theorem pred_eq (hN : IsNormalOn S E₀) {s : Node.{u} β} (hs : s ∈ S) :
    {t | t ∈ S ∧ t.len ∈ E₀ ∧ t < s} = (fun γ ↦ s.trunc γ) '' {γ | γ ∈ E₀ ∧ γ < s.len} := by
  ext t
  constructor
  · rintro ⟨-, htE, hts⟩
    exact ⟨t.len, ⟨htE, Node.len_lt_of_lt hts⟩, Node.eq_trunc_of_le hts.le⟩
  · rintro ⟨γ, ⟨hγE, hγs⟩, rfl⟩
    refine ⟨hN.isATree.isLowerSet (Node.trunc_le s γ) hs, ?_, Node.trunc_lt hγs⟩
    rw [Node.len_trunc_of_le hγs.le]
    exact hγE

end IsNormalOn

/-- Two pruned Aronszajn trees of sequences are normal on a common club (`E₀ = C₀ ∪ {0}` for the
splitting club `C₀` of the MR package, `ClubIso.exists_splitting_club`). -/
theorem exists_isNormalOn₂ {S : Set (Node.{u} β)} {T : Set (Node.{u} β')} (hS : IsATree S)
    (hSp : IsPruned S) (hT : IsATree T) (hTp : IsPruned T) :
    ∃ E₀ : Set Omega1.{u}, IsNormalOn S E₀ ∧ IsNormalOn T E₀ := by
  obtain ⟨C₀, hC₀, -, hsS, hsT⟩ := ClubIso.exists_splitting_club hS hSp hT hTp
  have hE₀ : IsClub (insert ⊥ C₀) := BasisN.isClub_insert_bot hC₀
  have hnext : ∀ γ : Omega1.{u}, nextE (insert ⊥ C₀) γ ∈ C₀ ∧ γ < nextE (insert ⊥ C₀) γ := by
    intro γ
    have hmem := nextE_mem hE₀.isCofinal γ
    have hlt := lt_nextE hE₀.isCofinal γ
    refine ⟨hmem.resolve_left fun h ↦ ?_, hlt⟩
    rw [h] at hlt
    exact not_lt_bot hlt
  refine ⟨insert ⊥ C₀, ⟨hS, hSp, hE₀, mem_insert _ _, fun s hs _ ↦ ?_⟩,
    ⟨hT, hTp, hE₀, mem_insert _ _, fun s hs _ ↦ ?_⟩⟩
  · exact hsS _ (hnext s.len).1 s hs (hnext s.len).2
  · exact hsT _ (hnext s.len).1 s hs (hnext s.len).2

/-- Normal Aronszajn trees on some club exist in ZFC: Todorčević's coherent tree `cohTree` of the
MR package. -/
theorem exists_isNormalOn_cohTree : ∃ E₀ : Set Omega1.{u}, IsNormalOn (cohTree.{u}) E₀ :=
  (exists_isNormalOn₂ isATree_cohTree isPruned_cohTree isATree_cohTree isPruned_cohTree).imp
    fun _ h ↦ h.1

/-- **Length preservation.** An order isomorphism `S ↾ E ≃o T ↾ E` between the club restrictions
of two lower sets of sequences preserves lengths (induction on the length). -/
theorem len_eq_of_orderIso {S : Set (Node.{u} β)} {T : Set (Node.{u} β')} (hS : IsLowerSet S)
    (hT : IsLowerSet T) {E : Set Omega1.{u}} (G : restrictClub S E ≃o restrictClub T E)
    (s : restrictClub S E) : (G s).1.len = s.1.len := by
  suffices h : ∀ α : Omega1.{u}, ∀ s : restrictClub S E, s.1.len = α → (G s).1.len = α from
    h _ s rfl
  intro α
  induction α using WellFoundedLT.induction with
  | _ α IH =>
  intro s hsα
  rcases lt_trichotomy (G s).1.len α with hlt | heq | hgt
  · exfalso
    have hγs : (G s).1.len ≤ s.1.len := hsα ▸ hlt.le
    let t : restrictClub S E := ⟨s.1.trunc (G s).1.len, hS (Node.trunc_le _ _) s.2.1, by
      rw [Node.len_trunc_of_le hγs]; exact (G s).2.2⟩
    have hts : t < s := show s.1.trunc (G s).1.len < s.1 from Node.trunc_lt (hsα ▸ hlt)
    have h1 : G t < G s := G.lt_iff_lt.mpr hts
    have h2 : (G t).1.len < (G s).1.len := Node.len_lt_of_lt h1
    have h3 : (G t).1.len = (G s).1.len := IH _ hlt t (Node.len_trunc_of_le hγs)
    exact h2.ne h3
  · exact heq
  · exfalso
    have hαG : α ≤ (G s).1.len := hgt.le
    let w : restrictClub T E := ⟨(G s).1.trunc α, hT (Node.trunc_le _ _) (G s).2.1, by
      rw [Node.len_trunc_of_le hαG, ← hsα]; exact s.2.2⟩
    have hw : w < G s := show (G s).1.trunc α < (G s).1 from Node.trunc_lt hgt
    have ht : G.symm w < s := by
      have := G.symm.lt_iff_lt.mpr hw
      rwa [G.symm_apply_apply] at this
    have hlen : (G.symm w).1.len < α := hsα ▸ Node.len_lt_of_lt ht
    have h1 := IH _ hlen (G.symm w) rfl
    rw [G.apply_symm_apply] at h1
    have h2 : w.1.len = α := Node.len_trunc_of_le hαG
    exact hlen.ne (h1.symm.trans h2)

end Moore2009
