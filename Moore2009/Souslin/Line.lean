/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.Souslin.Core
public import PaperLib.Topology.Order.SuslinLine.Defs

/-!
# Souslin lines contain no Countryman suborder (Moore 2009, Fact 2.4 and §3)

J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131.

* `Moore2009.Souslin.countable_of_pairwise_sep`: in a linear order with the order topology and the
  countable chain condition, a family of pairwise separated pairs, each with a point strictly
  between its endpoints, is countable.
* `Moore2009.Souslin.false_of_isSuslinLine`: no Countryman line order-embeds into a Souslin line.
-/

@[expose] public section

universe u

namespace Moore2009.Souslin

open Set TopologicalSpace Papers.martinez_ranero_wqo_aronszajn_lines_2011

/-- In a ccc linear order (order topology), a family of pairwise separated pairs of points of `C`
(read in `S` through an order embedding `g`) with nonempty open intervals is countable. -/
theorem countable_of_pairwise_sep {S : Type u} [LinearOrder S] [TopologicalSpace S]
    [OrderTopology S] (hS : HasSuslinProperty S) {C : Type u} [LinearOrder C] (g : C ↪o S)
    {M : Set (C × C)} (hM : ∀ p ∈ M, ∃ b, p.1 < b ∧ b < p.2) (hsep : M.Pairwise Sep) :
    M.Countable := by
  set f : C × C → Set S := fun p ↦ Ioo (g p.1) (g p.2) with hf
  have hne : ∀ p ∈ M, (f p).Nonempty := fun p hp ↦ by
    obtain ⟨b, hb1, hb2⟩ := hM p hp
    exact ⟨g b, g.strictMono hb1, g.strictMono hb2⟩
  have hdisj : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint (f p) (f q) := by
    intro p hp q hq hpq
    refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    rcases hsep hp hq hpq with h | h
    · exact (hx1.2.trans (g.strictMono h)).not_gt hx2.1
    · exact (hx2.2.trans (g.strictMono h)).not_gt hx1.1
  have hinj : InjOn f M := by
    intro p hp q hq heq
    by_contra hpq
    obtain ⟨x, hx⟩ := hne p hp
    exact Set.disjoint_left.mp (hdisj p hp q hq hpq) hx (heq ▸ hx)
  have hcell : IsCellularFamily (f '' M) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨isOpen_Ioo, hne p hp⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne'
      exact hdisj p hp q hq fun h ↦ hne' (h ▸ rfl)
  have hc : (f '' M).Countable := Cardinal.le_aleph0_iff_set_countable.mp
    ((card_le_cellularity_of_isCellularFamily hcell).trans hS)
  exact countable_of_injective_of_countable_image hinj hc

/-- **No Countryman line inside a Souslin line.** If `S` is a Souslin line (order topology, ccc,
not separable) and `C` is Countryman, then `C` does not order-embed into `S`. -/
theorem false_of_isSuslinLine {S : Type u} [LinearOrder S] [TopologicalSpace S]
    (hS : IsSuslinLine S) {C : Type u} [LinearOrder C] (hC : IsCountryman C) (g : C ↪o S) :
    False := by
  have := hS.orderTopology
  obtain ⟨M, hMG, hMc, hMsep⟩ := exists_uncountable_sep hC {p | ∃ b, p.1 < b ∧ b < p.2}
    (fun p ⟨b, h1, h2⟩ ↦ h1.trans h2) (fun D hD ↦ by
      obtain ⟨a, b, c, hab, hbc, hD'⟩ := exists_pair_avoiding hC.isAronszajnLine hD
      exact ⟨(a, c), ⟨b, hab, hbc⟩, hD'⟩)
  exact hMc (countable_of_pairwise_sep hS.hasSuslinProperty g hMG hMsep)

end Moore2009.Souslin
