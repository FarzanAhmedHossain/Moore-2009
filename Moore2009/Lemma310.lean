/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.RespPoset
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.Promise

/-!
# Moore 2009, Lemma 3.10 (the density lemma)

J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131, Lemma 3.10:
for Aronszajn lines `A` and `C` (`C` need not be Countryman), if `C` is non stationary and
`ℵ₁`-dense then every `D_α = {q ∈ Q : α ∈ dom q}` is dense in `Q`; similarly, if `A` is non
stationary and `ℵ₁`-dense then every `R_β = {q ∈ Q : β ∈ ran q}` is dense in `Q`.

Moore's poset `Q` consists of the conditions of `Q₀` respecting a club `E` of elementary ordinals
(Definition 3.5). The MR package's `Univ.Minimality.RespCond ιA ιC E` is `Q` for the club `E`,
and its density lemma (`Univ.Minimality.isDenseSet_domSet`) uses, instead of elementarity, the
closure properties `Univ.Minimality.IsGood` of the points of `E`, which hold on a club. We state
Lemma 3.10 in this ZFC form: **there is a club `E₀` such that for every club `E ⊆ E₀` the sets
are dense in `RespCond ιA ιC E`.** This is how Lemma 3.10 is used in Theorem 1.1
(`Moore2009.theorem_1_1_of_orderEmbedding`). Moore's exact form (density for his club of
elementary, fast enough ordinals) is not formalized: `IsGood` is relative to one fixed
filtration, while an elementary submodel only contains some filtration.

* `Moore2009.rangeSet`: Moore's `R_β`.
* `Moore2009.lemma_3_10_dom`: the first half (proved from the MR package).
* `Moore2009.lemma_3_10_range`: the second half (`ℵ₁`-dense non stationary `A` ⇒ `R_β` dense).
* `Moore2009.lemma_3_10`: both halves for a single club `E₀` (proved from the two halves).
-/

@[expose] public section

universe u

namespace Moore2009

open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

variable {A C : Type u} [LinearOrder A] [LinearOrder C]

/-- Moore's `R_β` (Lemma 3.10): the conditions of `Q` having `β ∈ C` in their range. The
domain-side `D_α` is the MR package's `Univ.Minimality.domSet`. -/
def rangeSet (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u}) (E : Set Omega1.{u}) (c : C) :
    Set (RespCond ιA ιC E) :=
  {q | ∃ a, (a, c) ∈ q.graph}

/-- **Lemma 3.10**, first half (Moore 2009; ZFC): if `A`, `C` are Aronszajn lines and `C` is non
stationary and `ℵ₁`-dense, then there is a club `E₀` such that for every club `E ⊆ E₀` and every
`α ∈ A`, the set `D_α` of conditions of `Q = RespCond ιA ιC E` with `α` in their domain is dense. -/
theorem lemma_3_10_dom (hA : Order.IsAronszajnLine A) (hC : Order.IsAronszajnLine C)
    (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u}) (hns : IsNonStationary C)
    (hd : IsAleph1Dense C) :
    ∃ E₀ : Set Omega1.{u}, IsClub E₀ ∧ ∀ E ⊆ E₀, IsClub E →
      ∀ a : A, Order.IsDenseSet (domSet ιA ιC E a) := by
  obtain ⟨Dfil, hfc, hfm, hfl, hfu, hcomp⟩ := hns
  obtain ⟨E₀, hE₀, hE₀P⟩ := (clubMany_isGood ιA ιC Dfil hA hC hd hfc hfm hfl hfu).exists_club
  exact ⟨E₀, hE₀, fun E hEE₀ hE a ↦
    isDenseSet_domSet hE (fun ε hε ↦ hE₀P (hEE₀ hε)) hcomp hd a⟩

/-- Swapping the coordinates of a condition: the graph of `q⁻¹`, a condition of the poset for
the pair `(C, A)` (the order condition and respect are symmetric in the two lines). -/
def swapCond {ιA : A ≃ Omega1.{u}} {ιC : C ≃ Omega1.{u}} {E : Set Omega1.{u}}
    (q : RespCond ιA ιC E) : RespCond ιC ιA E where
  graph := q.graph.map (Equiv.prodComm A C).toEmbedding
  orderCond := by
    intro p hp p' hp'
    simp only [Finset.mem_map_equiv, Equiv.prodComm_symm, Equiv.prodComm_apply] at hp hp'
    exact (q.orderCond _ hp _ hp').symm
  respects := by
    intro ε hε
    obtain ⟨h1, h2⟩ := q.respects ε hε
    refine ⟨fun p hp ↦ ?_, fun p hp p' hp' hne ↦ ?_⟩
    · simp only [Finset.mem_map_equiv, Equiv.prodComm_symm, Equiv.prodComm_apply] at hp
      exact (h1 _ hp).symm
    · simp only [Finset.mem_map_equiv, Equiv.prodComm_symm, Equiv.prodComm_apply] at hp hp'
      have hne' : p.2 ≠ p'.2 := fun h ↦ hne (q.orderCond.eq_of_eq hp hp' h)
      exact (h2 _ hp _ hp' hne').symm

theorem mem_swapCond_graph {ιA : A ≃ Omega1.{u}} {ιC : C ≃ Omega1.{u}}
    {E : Set Omega1.{u}} (q : RespCond ιA ιC E) (p : C × A) :
    p ∈ (swapCond q).graph ↔ p.swap ∈ q.graph := by
  simp [swapCond, Finset.mem_map_equiv]

/-- **Lemma 3.10**, second half (Moore 2009; ZFC): if `A`, `C` are Aronszajn lines and `A` is non
stationary and `ℵ₁`-dense, then there is a club `E₀` such that for every club `E ⊆ E₀` and every
`β ∈ C`, the set `R_β` of conditions of `Q = RespCond ιA ιC E` with `β` in their range is
dense. -/
theorem lemma_3_10_range (hA : Order.IsAronszajnLine A) (hC : Order.IsAronszajnLine C)
    (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u}) (hns : IsNonStationary A)
    (hd : IsAleph1Dense A) :
    ∃ E₀ : Set Omega1.{u}, IsClub E₀ ∧ ∀ E ⊆ E₀, IsClub E →
      ∀ c : C, Order.IsDenseSet (rangeSet ιA ιC E c) := by
  obtain ⟨Afil, hfc, hfm, hfl, hfu, hcomp⟩ := hns
  obtain ⟨E₀, hE₀, hE₀P⟩ := (clubMany_isGood ιC ιA Afil hC hA hd hfc hfm hfl hfu).exists_club
  refine ⟨E₀, hE₀, fun E hEE₀ hE c ↦ Order.isDenseSet_iff.mpr fun q ↦ ?_⟩
  obtain ⟨r, ⟨a, ha⟩, hr⟩ :=
    Order.isDenseSet_iff.mp (isDenseSet_domSet hE (fun ε hε ↦ hE₀P (hEE₀ hε)) hcomp hd c)
      (swapCond q)
  refine ⟨swapCond r, ⟨a, (mem_swapCond_graph r _).mpr ha⟩,
    RespCond.le_iff.mpr fun p hp ↦ ?_⟩
  rw [mem_swapCond_graph]
  exact RespCond.le_iff.mp hr ((mem_swapCond_graph q _).mpr (by simpa using hp))

/-- **Lemma 3.10** (Moore 2009; ZFC), both halves for one club: if `A`, `C` are Aronszajn lines,
there is a club `E₀` such that for every club `E ⊆ E₀`, in `Q = RespCond ιA ιC E`:
if `C` is non stationary and `ℵ₁`-dense then every `D_α` is dense, and if `A` is non stationary
and `ℵ₁`-dense then every `R_β` is dense. -/
theorem lemma_3_10 (hA : Order.IsAronszajnLine A) (hC : Order.IsAronszajnLine C)
    (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u}) :
    ∃ E₀ : Set Omega1.{u}, IsClub E₀ ∧ ∀ E ⊆ E₀, IsClub E →
      (IsNonStationary C → IsAleph1Dense C → ∀ a : A, Order.IsDenseSet (domSet ιA ιC E a)) ∧
      (IsNonStationary A → IsAleph1Dense A → ∀ c : C, Order.IsDenseSet (rangeSet ιA ιC E c)) := by
  obtain ⟨E', hE', -⟩ := (clubMany_not_isMin.{u}).exists_club
  have H1 : ∃ E₁ : Set Omega1.{u}, IsClub E₁ ∧ ∀ E ⊆ E₁, IsClub E →
      IsNonStationary C → IsAleph1Dense C → ∀ a : A, Order.IsDenseSet (domSet ιA ιC E a) := by
    by_cases h : IsNonStationary C ∧ IsAleph1Dense C
    · obtain ⟨E₁, h1, h2⟩ := lemma_3_10_dom hA hC ιA ιC h.1 h.2
      exact ⟨E₁, h1, fun E hE hEc _ _ ↦ h2 E hE hEc⟩
    · exact ⟨E', hE', fun _ _ _ hn hd ↦ absurd ⟨hn, hd⟩ h⟩
  have H2 : ∃ E₂ : Set Omega1.{u}, IsClub E₂ ∧ ∀ E ⊆ E₂, IsClub E →
      IsNonStationary A → IsAleph1Dense A → ∀ c : C, Order.IsDenseSet (rangeSet ιA ιC E c) := by
    by_cases h : IsNonStationary A ∧ IsAleph1Dense A
    · obtain ⟨E₂, h1, h2⟩ := lemma_3_10_range hA hC ιA ιC h.1 h.2
      exact ⟨E₂, h1, fun E hE hEc _ _ ↦ h2 E hE hEc⟩
    · exact ⟨E', hE', fun _ _ _ hn hd ↦ absurd ⟨hn, hd⟩ h⟩
  obtain ⟨E₁, hE₁, h₁⟩ := H1
  obtain ⟨E₂, hE₂, h₂⟩ := H2
  exact ⟨E₁ ∩ E₂, Omega1.isClub_inter hE₁ hE₂, fun E hE hEc ↦
    ⟨h₁ E (hE.trans Set.inter_subset_left) hEc, h₂ E (hE.trans Set.inter_subset_right) hEc⟩⟩

end Moore2009
