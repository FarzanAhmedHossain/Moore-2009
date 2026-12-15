/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Countryman
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.Delta

/-!
# The order-theoretic core of Fact 2.4 (Moore 2009)

J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131.

* `Moore2009.Souslin.exists_pair_avoiding`: in an Aronszajn line, every countable set `D` misses
  some closed interval `[a, c]` with a point strictly between `a` and `c`.
* `Moore2009.Souslin.false_of_isCountryman`: let `G` be a family of pairs `a < c` of a
  Countryman line such that every countable set misses `[a, c]` for some `(a, c) ∈ G`. Then `G`
  contains an uncountable family of pairs whose intervals are pairwise disjoint (stated in the
  contrapositive form). This is the combinatorial heart of Fact 2.4: a maximal family of pairs that
  are "weakly separated" is uncountable by the first item, and on one chain of a countable chain
  cover of `C × C` weak separation becomes disjointness of the intervals.
-/

@[expose] public section

universe u

namespace Moore2009.Souslin

open Set Papers.martinez_ranero_wqo_aronszajn_lines_2011

variable {C : Type u} [LinearOrder C]

/-- Two pairs span disjoint closed intervals, one entirely to the left of the other. -/
def Sep (p q : C × C) : Prop := p.2 < q.1 ∨ q.2 < p.1

/-- The endpoints of `q` lie outside the closed interval spanned by `p`. -/
def Out (p q : C × C) : Prop := q.1 ∉ Icc p.1 p.2 ∧ q.2 ∉ Icc p.1 p.2

/-- Weak separation: the endpoints of one pair avoid the interval spanned by the other. -/
def WSep (p q : C × C) : Prop := Out p q ∨ Out q p

theorem WSep.symm {p q : C × C} (h : WSep p q) : WSep q p := Or.symm h

/-- On a chain of the product order, weak separation is separation. -/
theorem sep_of_wsep_of_le {p q : C × C} (h : WSep p q) (hle : p ≤ q) :
    p.2 < q.1 := by
  rcases h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · by_contra h
    exact h1 ⟨hle.1, not_lt.mp h⟩
  · by_contra h
    exact h2 ⟨not_lt.mp h, hle.2⟩

theorem sep_of_wsep_of_comparable {p q : C × C} (h : WSep p q) (hle : p ≤ q ∨ q ≤ p) :
    Sep p q := by
  rcases hle with hle | hle
  · exact Or.inl (sep_of_wsep_of_le h hle)
  · exact Or.inr (sep_of_wsep_of_le h.symm hle)

/-- In an Aronszajn line, every countable set `D` misses some closed interval `[a, c]` which has
a point strictly between `a` and `c`. -/
theorem exists_pair_avoiding (hA : Order.IsAronszajnLine C) {D : Set C} (hD : D.Countable) :
    ∃ a b c : C, a < b ∧ b < c ∧ ∀ d ∈ D, d ∉ Icc a c := by
  by_contra h
  push Not at h
  -- `J`: points outside `D` with a `D`-free interval reaching down to another point outside `D`
  set J : Set C := {r | r ∉ D ∧ ∃ r₀, r₀ ∉ D ∧ r₀ < r ∧ ∀ d ∈ D, d ∉ Icc r₀ r} with hJ
  set R : Set C := {r | r ∉ D ∧ r ∉ J} with hR
  have hRc : R.Countable := by
    refine Univ.Minimality.countable_of_separated hA hD fun r hr r' hr' hlt ↦ ?_
    by_contra hno
    push Not at hno
    refine hr'.2 ⟨hr'.1, r, hr.1, hlt, fun d hd hdI ↦ ?_⟩
    have hne : d ≠ r' := fun he ↦ hr'.1 (he ▸ hd)
    exact (hno d hd hdI.1).not_gt (lt_of_le_of_ne hdI.2 hne)
  -- three points with a `D`-free outer interval are impossible
  have no3 : ∀ a b c : C, a < b → b < c → ∀ (hab : ∀ d ∈ D, d ∉ Icc a b)
      (hbc : ∀ d ∈ D, d ∉ Icc b c), False := by
    intro a b c hab hbc h1 h2
    obtain ⟨d, hd, hdI⟩ := h a b c hab hbc
    rcases le_total d b with hdb | hdb
    · exact h1 d hd ⟨hdI.1, hdb⟩
    · exact h2 d hd ⟨hdb, hdI.2⟩
  have hJc : J.Countable := by
    have hex : ∀ r ∈ J, ∃ r₀, r₀ ∉ D ∧ r₀ < r ∧ ∀ d ∈ D, d ∉ Icc r₀ r := fun r hr ↦ hr.2
    choose! g hg using hex
    refine MapsTo.countable_of_injOn (f := g) (t := R) ?_ ?_ hRc
    · intro r hr
      refine ⟨(hg r hr).1, fun hgr ↦ ?_⟩
      obtain ⟨-, r₀, -, h0, h0D⟩ := hgr
      exact no3 r₀ (g r) r h0 (hg r hr).2.1 h0D (hg r hr).2.2
    · intro r hr r' hr' heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h2 := (hg r' hr').2.2
        rw [← heq] at h2
        exact no3 (g r) r r' (hg r hr).2.1 hlt (hg r hr).2.2
          (fun d hd hdI ↦ h2 d hd ⟨(hg r hr).2.1.le.trans hdI.1, hdI.2⟩)
      · have h2 := (hg r hr).2.2
        rw [heq] at h2
        exact no3 (g r') r' r (hg r' hr').2.1 hlt (hg r' hr').2.2
          (fun d hd hdI ↦ h2 d hd ⟨(hg r' hr').2.1.le.trans hdI.1, hdI.2⟩)
  have : Uncountable C := hA.1
  refine not_countable_univ ((hD.union (hJc.union hRc)).mono fun r _ ↦ ?_)
  by_cases hrD : r ∈ D
  · exact Or.inl hrD
  · by_cases hrJ : r ∈ J
    · exact Or.inr (Or.inl hrJ)
    · exact Or.inr (Or.inr ⟨hrD, hrJ⟩)

/-- **Core of Fact 2.4.** Let `G` be a set of pairs `a < c` of a Countryman line such that every
countable set misses `[a, c]` for some `(a, c) ∈ G`. Then some uncountable `M ⊆ G` consists of
pairwise separated pairs. -/
theorem exists_uncountable_sep (hC : IsCountryman C) (G : Set (C × C))
    (hG : ∀ p ∈ G, p.1 < p.2)
    (hsupply : ∀ D : Set C, D.Countable → ∃ p ∈ G, ∀ d ∈ D, d ∉ Icc p.1 p.2) :
    ∃ M ⊆ G, ¬ M.Countable ∧ M.Pairwise Sep := by
  -- a maximal weakly separated family
  obtain ⟨M, hM⟩ := zorn_subset {M : Set (C × C) | M ⊆ G ∧ M.Pairwise WSep} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs ↦ (hc hs).1, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    rintro p ⟨s, hs, hp⟩ q ⟨s', hs', hq⟩ hpq
    rcases eq_or_ne s s' with rfl | hne
    · exact (hc hs).2 hp hq hpq
    rcases hchain hs hs' hne with h | h
    · exact (hc hs').2 (h hp) hq hpq
    · exact (hc hs).2 hp (h hq) hpq)
  have hMG := hM.prop.1
  have hMunc : ¬ M.Countable := by
    intro hMc
    obtain ⟨p, hpG, hpD⟩ := hsupply (Prod.fst '' M ∪ Prod.snd '' M)
      ((hMc.image _).union (hMc.image _))
    have hpM : p ∉ M := fun hp ↦
      hpD p.1 (Or.inl (mem_image_of_mem _ hp)) ⟨le_rfl, (hG p hpG).le⟩
    have hins : insert p M ∈ {M : Set (C × C) | M ⊆ G ∧ M.Pairwise WSep} := by
      refine ⟨insert_subset hpG hMG, pairwise_insert.mpr ⟨hM.prop.2, fun q hq _ ↦ ?_⟩⟩
      have hout : Out p q :=
        ⟨hpD q.1 (Or.inl (mem_image_of_mem _ hq)), hpD q.2 (Or.inr (mem_image_of_mem _ hq))⟩
      exact ⟨Or.inl hout, Or.inr hout⟩
    exact hpM (hM.eq_of_subset hins (subset_insert p M) ▸ mem_insert p M)
  obtain ⟨-, K, hK, hKc⟩ := hC
  obtain ⟨n, hn⟩ : ∃ n, ¬ (M ∩ K n).Countable := by
    by_contra! hall
    refine hMunc ((countable_iUnion hall).mono fun p hp ↦ ?_)
    obtain ⟨m, hm⟩ := hK p
    exact mem_iUnion.mpr ⟨m, hp, hm⟩
  refine ⟨M ∩ K n, inter_subset_left.trans hMG, hn, fun p hp q hq hpq ↦ ?_⟩
  exact sep_of_wsep_of_comparable (hM.prop.2 hp.1 hq.1 hpq) (hKc n hp.2 hq.2 hpq)

end Moore2009.Souslin
