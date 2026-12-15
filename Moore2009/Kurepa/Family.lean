/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.DefsProps

/-!
# The conclusion of Theorem 4.2 bounds almost disjoint families of subtrees

Moore 2009, §6. The core of the remark "the conclusion of Theorem 4.2 implies there are no Kurepa
trees": if `PhiProp T F` holds for every family `F` of subtrees of an A-tree `T`, then `T` has no
family of `ℵ₂` distinct subtrees with pairwise countable intersections
(`Moore2009.Kurepa.not_aleph_two_le_of_phiProp`).

Proof. Apply `PhiProp` to the whole family `F = {W i}`; it names only `ℵ₁` members `U ξ` of `F`,
so some `W i` is not among them. Then `W i` meets every `U ξ` and every `V ξ` in a countable set,
of height bounded by some `h ξ < ω₁`. At a closure point `δ` of `h` that is also a limit of
`E ∩ closurePoints h`, a node of `W i` of height `δ` can satisfy neither alternative of `PhiProp`.
-/

@[expose] public section

universe u

namespace Moore2009.Kurepa

open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
open Cardinal Set

variable {β : Type}

/-- `#ω₁ = ℵ₁`. -/
theorem mk_omega1 : #Omega1.{u} = Cardinal.aleph 1 := by
  change #((Cardinal.aleph.{u} 1).ord.ToType) = Cardinal.aleph 1
  rw [Cardinal.mk_ord_toType]

/-- A subtree of an A-tree is an A-tree. -/
theorem IsATree.of_isSubtree {T U : Set (Node.{u} β)} (hT : IsATree T) (hU : IsSubtree T U) :
    IsATree U where
  isLowerSet := hU.2.1
  not_countable := hU.2.2
  countable_level α := (hT.countable_level α).mono fun t ht ↦ (⟨hU.1 ht.1, ht.2⟩ : t ∈ level T α)
  countable_of_isChain c hc hch := hT.countable_of_isChain c (hc.trans hU.1) hch

/-- If `ℵ₂ ≤ #ι` and `W` is injective, then some `W i` is not a value of a given
`ω₁`-sequence. -/
theorem exists_forall_ne {ι : Type u} {γ : Type*} (W : ι → γ) (hW : Function.Injective W)
    (hι : Cardinal.aleph 2 ≤ #ι) (U : Omega1.{u} → γ) : ∃ i, ∀ ξ, U ξ ≠ W i := by
  by_contra hcon
  push Not at hcon
  choose g hg using hcon
  have hinj : Function.Injective g := fun i j hij ↦ hW (by rw [← hg i, ← hg j, hij])
  have h1 := Cardinal.mk_le_of_injective hinj
  rw [mk_omega1] at h1
  exact absurd (hι.trans h1) (not_le.mpr (Cardinal.aleph_lt_aleph.mpr (by norm_num)))

/-- **Core of the §6 remark.** If the conclusion of Theorem 4.2 holds for all families of subtrees
of `T`, then `T` carries no family of `ℵ₂` distinct subtrees with pairwise countable
intersections. -/
theorem not_aleph_two_le_of_phiProp {T : Set (Node.{u} β)} (hT : IsATree T)
    (hΦ : ∀ F : Set (Set (Node.{u} β)), (∀ U ∈ F, IsSubtree T U) → PhiProp T F)
    {ι : Type u} (W : ι → Set (Node.{u} β)) (hWsub : ∀ i, IsSubtree T (W i))
    (hWinj : Function.Injective W) (hWdisj : ∀ i j, i ≠ j → (W i ∩ W j).Countable) :
    ¬ Cardinal.aleph 2 ≤ #ι := by
  intro hι
  obtain ⟨U, V, E, hE, hU, hV, hcov⟩ := hΦ (range W) (by rintro _ ⟨i, rfl⟩; exact hWsub i)
  obtain ⟨i, hi⟩ := exists_forall_ne W hWinj hι U
  -- `W i` meets every `U ξ ∪ V ξ` in a countable set
  have hcount : ∀ ξ, (W i ∩ (U ξ ∪ V ξ)).Countable := by
    intro ξ
    rw [inter_union_distrib_left]
    refine Countable.union ?_ ?_
    · rcases hU ξ with ⟨j, hj⟩ | h0
      · have hji : j ≠ i := fun h ↦ hi ξ (by rw [← hj, h])
        rw [← hj, inter_comm]
        exact hWdisj j i hji
      · simp [h0]
    · rcases hV ξ with hp | h0
      · rw [inter_comm]
        exact hp.2 (W i) (mem_range_self i)
      · simp [h0]
  have hbd : ∀ ξ, ∃ x : Omega1.{u}, ∀ t ∈ W i ∩ (U ξ ∪ V ξ), t.len < x := by
    intro ξ
    obtain ⟨x, hx⟩ := Omega1.exists_gt_of_countable ((hcount ξ).image fun t ↦ t.len)
    exact ⟨x, fun t ht ↦ hx _ (mem_image_of_mem _ ht)⟩
  choose h hh using hbd
  set D := E ∩ closurePoints {h} with hD
  have hDc : IsClub D := Omega1.isClub_inter hE (isClub_closurePoints (countable_singleton h))
  obtain ⟨δ, hδacc⟩ := (isClub_acc hDc).isCofinal.nonempty
  have hδD : δ ∈ D := acc_subset hDc.dirSupClosed hδacc
  have hTi : IsATree (W i) := IsATree.of_isSubtree hT (hWsub i)
  obtain ⟨t, htW, htlen⟩ := hTi.nonempty_level δ
  have hδC : ∀ ξ < δ, h ξ < δ := hδD.2.2 h rfl
  rcases hcov t ((hWsub i).1 htW) (htlen ▸ hδD.1) with ⟨ξ, hξ, htV⟩ | ⟨δt, hδt, hν⟩
  · rw [htlen] at hξ
    have := hh ξ t ⟨htW, Or.inr htV⟩
    rw [htlen] at this
    exact absurd (hδC ξ hξ) (not_lt.mpr this.le)
  · rw [htlen] at hδt
    obtain ⟨ν, hνD, hδtν, hνδ⟩ := hδacc.2 δt hδt
    obtain ⟨ξ, hξν, htU⟩ := hν ν hνD.1 hδtν (htlen ▸ hνδ)
    have hmem : t.trunc ν ∈ W i := hTi.trunc_mem htW ν
    have hlen : (t.trunc ν).len = ν := Node.len_trunc_of_le (htlen ▸ hνδ.le)
    have := hh ξ (t.trunc ν) ⟨hmem, Or.inl htU⟩
    rw [hlen] at this
    exact absurd (hνD.2.2 h rfl ξ hξν) (not_lt.mpr this.le)

end Moore2009.Kurepa
