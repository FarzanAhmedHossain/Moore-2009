/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Countryman
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.DefsLine
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.SetTheory.IteratedProperForcing.ProperForcingAxiom
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.Main
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.MA
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.ChainClub
import Moore2009.Lemma310
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Moore

/-!
# Moore 2009, Theorem 1.1 (`MA_ℵ₁`)

J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131, Theorem 1.1:
assuming `MA_ℵ₁`, every two `ℵ₁`-dense non stationary Countryman lines are isomorphic or reverse
isomorphic; in particular, for a Countryman line `C`, the lines `C` and `−C` form a two element
basis for the Countryman lines.

The MR package proves only the embedding form (`Univ.Minimality.embed_of_countryman`: under
`MA_ℵ₁`, if `A` is Countryman, `D` is `ℵ₁`-dense and non stationary, and `D ↪o A`, then
`A ↪o D`), and the basis clause only under PFA (`IsCountryman.equi_or_equi_orderDual`).

## The orientation gap and its repair

Moore's sketch (after Lemma 3.6) builds the c.c.c. poset `Q` from Lemma 3.6, whose hypothesis is
that `C` is isomorphic to a suborder of `A`; the sketch does not say where such an embedding
comes from, and without it `Q` need not be c.c.c. (if `A ≅ −C` there is no isomorphism `A ≅ C`).
The proof here is split accordingly.

* The core (`Moore2009.theorem_1_1_of_orderEmbedding`) assumes an embedding `f : C ↪o A` and is
  proved in full: the poset is the MR package's `RespCond ιA ιC E` for a club `E` contained in
  the club of the package's proof of `embed_of_countryman` (closure points, coherence with `f`,
  and the chain clubs of Lemma 3.3 for a chain cover of `A²`, which gives c.c.c. via the
  package's `hasCCC`; this is Lemmas 3.3, 3.4, 3.6 with `C` replaced by its copy `f[C] ⊆ A`) and
  in the club of Lemma 3.10's range half (`Moore2009.lemma_3_10_range`). One application of
  `MA_ℵ₁` to the `ℵ₁` dense sets `D_a`, `R_c` gives a filter whose union is a strictly
  increasing surjection `A → C`.
* The orientation is supplied by the basis clause (`Moore2009.theorem_1_1_basis`): `C ↪o A` or
  `−C ↪o A`; in the second case the core is applied to `−C`, which is again `ℵ₁`-dense and non
  stationary (`Moore2009.isAleph1Dense_orderDual`, `Moore2009.isNonStationary_orderDual`).
* The basis clause is derived from the orientation lemma
  `Moore2009.isCountryman_sumLex_or_sumLex_orderDual` (`C ⊕ D` or `C ⊕ (−D)` is Countryman),
  via minimality of Countryman lines (`Univ.mooreMinimality`): a Countryman `C ⊕ D` embeds into
  its uncountable suborder `D`. Conversely the basis clause gives the orientation lemma
  (`Moore2009.isCountryman_sumLex_or_sumLex_orderDual_iff`), so the orientation lemma is
  exactly the missing input.
* **The orientation lemma does not follow from `MA_ℵ₁`.** It was claimed in Todorčević's *Walks
  on ordinals* (Corollary 2.1.13), which Moore's Theorem 1.1 relies on, but it is consistent with
  `MA_ℵ₁` that there are `2^ℵ₁` pairwise far Countryman lines (no uncountable suborder of one is
  isomorphic or reverse isomorphic to a suborder of another): J. T. Moore and S. Todorčević,
  *Forcing axioms and the structure theory of Aronszajn trees*, arXiv:2610.05574, Theorem 4.3(2)
  and Remark 4.4 (which notes that this contradicts Theorem 1.1 as printed and that the paper's
  proofs establish minimality of Countryman lines); independently L. Polymeris, *Countryman basis
  and club-isomorphisms under MA(ω₁)*, arXiv:2610.05582, Theorem A. So Theorem 1.1 as printed is
  not a theorem of `MA_ℵ₁` (given the consistency of ZFC), and no `MA_ℵ₁`-only form is stated
  here. This file takes it as an explicit hypothesis (`Moore2009.CountrymanOrientation`) and
  proves it under PFA (`Moore2009.countrymanOrientation_of_pfa`).
* **The corrected hypothesis.** The orientation lemma holds under `MA_ℵ₁` plus "any two normal
  Aronszajn trees are club isomorphic" (the hypothesis named by Polymeris, footnote 2, and by
  J. Krueger and E. Martinez Mendoza, arXiv:2607.23757, footnote 4). This is proved in
  `Moore2009/ClubIso/Main.lean`: `Moore2009.ClubIsoHyp` formalizes the hypothesis,
  `Moore2009.countrymanOrientation_of_ma_clubIso` proves the orientation lemma from it and
  `MA_ℵ₁`, and `Moore2009.theorem_1_1_basis_clubIso`, `Moore2009.theorem_1_1_clubIso` are
  Theorem 1.1 from `MA_ℵ₁` and `ClubIsoHyp` (which PFA implies, `Moore2009.clubIsoHyp_of_pfa`).
  The textbook statement for abstract trees, `Moore2009.StdClubIsoHyp`, implies `ClubIsoHyp`
  (`Moore2009.clubIsoHyp_of_std`, `Moore2009/ClubIso/Std.lean`), and PFA implies it
  (`Moore2009.stdClubIsoHyp_of_pfa`, `Moore2009/ClubIso/StdPFA.lean`). Theorem 1.1 also follows from
  `MA_ℵ₁` and the weaker (2′) of Krueger–Martinez Mendoza (any two normal Aronszajn trees contain
  normal downwards closed subtrees which are club isomorphic): `Moore2009.ClubIsoHyp2`,
  `Moore2009.theorem_1_1_clubIso2`, and from its abstract form `Moore2009.StdClubIsoHyp2Inf`
  (implied by `Moore2009.StdClubIsoHyp2KMM`, which is (2′) verbatim),
  `Moore2009.theorem_1_1_stdClubIso2` (`Moore2009/ClubIso/Weak.lean`, `WeakStd.lean`). Using
  (2′) for Theorem 1.1 is a strengthening made in this formalization.

* `Moore2009.CountrymanOrientation`: the orientation lemma, as a proposition;
  `Moore2009.countrymanOrientation_of_pfa`: it holds under PFA.
* `Moore2009.theorem_1_1_basis`: the basis clause of Theorem 1.1 (`MA_ℵ₁` + orientation).
* `Moore2009.theorem_1_1_of_orderEmbedding`: the isomorphism, given `C ↪o A` (`MA_ℵ₁`; complete).
* `Moore2009.theorem_1_1`: **Theorem 1.1** (`MA_ℵ₁` + orientation);
  `Moore2009.theorem_1_1_of_pfa`: Theorem 1.1 under PFA, unconditionally.
-/

@[expose] public section

universe u

namespace Moore2009

open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

/-- `MA_ℵ₁`: if `C ⊕ X` is Countryman and `X` is uncountable, then `C ↪o X`, by minimality of
the Countryman line `C ⊕ X` (`Univ.mooreMinimality`) applied to its uncountable suborder `X`. -/
theorem orderEmbedding_of_isCountryman_sumLex
    (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {C X : Type u} [LinearOrder C] [LinearOrder X] (hX : Uncountable X)
    (h : IsCountryman (C ⊕ₗ X)) : Nonempty (C ↪o X) := by
  let i : C ↪o C ⊕ₗ X :=
    OrderEmbedding.ofStrictMono (fun c ↦ toLex (Sum.inl c))
      fun _ _ h ↦ Sum.Lex.inl_lt_inl_iff.mpr h
  let j := PaperLib.Order.Laver.inrEmb C X
  have hS : Uncountable (Set.range j) := j.orderIso.toEquiv.uncountable_iff.mp hX
  obtain ⟨g⟩ := Univ.mooreMinimality hMA _ h _ hS
  exact ⟨i.trans (g.trans j.orderIso.symm.toOrderEmbedding)⟩

/-- If `C` embeds into a Countryman line `D`, then `C ⊕ D` is Countryman: it embeds into the
Countryman line `D ×ₗ D` (`IsCountryman.lexSquare`), sending `C` into `{x₀} × D` and `D` onto
`{x₁} × D` for some `x₀ < x₁`. -/
theorem isCountryman_sumLex_of_orderEmbedding {C D : Type u} [LinearOrder C] [LinearOrder D]
    (hD : IsCountryman D) (f : C ↪o D) : IsCountryman (C ⊕ₗ D) := by
  have hDu : Uncountable D := hD.uncountable
  obtain ⟨x₀, x₁, hx⟩ := exists_pair_lt D
  let g : C ⊕ₗ D → D ×ₗ D := fun s ↦ Sum.elim (fun c ↦ toLex (x₀, f c)) (fun d ↦ toLex (x₁, d))
    (ofLex s)
  have hg : StrictMono g := by
    rintro (c | d) (c' | d') h
    · exact Prod.Lex.lt_iff.mpr
        (Or.inr ⟨rfl, f.lt_iff_lt.mpr (Sum.Lex.inl_lt_inl_iff.mp h)⟩)
    · exact Prod.Lex.lt_iff.mpr (Or.inl hx)
    · exact absurd h Sum.Lex.not_inr_lt_inl
    · exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, Sum.Lex.inr_lt_inr_iff.mp h⟩)
  refine hD.lexSquare.of_orderEmbedding (OrderEmbedding.ofStrictMono g hg) ?_
  exact (Function.Injective.uncountable (f := fun d : D ↦ toLex (Sum.inr d : C ⊕ D))
    fun _ _ h ↦ Sum.inr_injective (toLex.injective h))

/-- Under `MA_ℵ₁`, the orientation lemma is equivalent to the basis clause of **Theorem 1.1**
for the pair `C`, `D`: so the orientation input that the paper's sketch leaves implicit is
exactly the basis clause, no more and no less. -/
theorem isCountryman_sumLex_or_sumLex_orderDual_iff
    (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {C D : Type u} [LinearOrder C] [LinearOrder D] (hD : IsCountryman D) :
    (IsCountryman (C ⊕ₗ D) ∨ IsCountryman (C ⊕ₗ Dᵒᵈ)) ↔
      (Nonempty (C ↪o D) ∨ Nonempty (Cᵒᵈ ↪o D)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h
    · exact Or.inl (orderEmbedding_of_isCountryman_sumLex hMA hD.uncountable h)
    · obtain ⟨f⟩ := orderEmbedding_of_isCountryman_sumLex hMA hD.orderDual.uncountable h
      exact Or.inr ⟨f.dual.trans (OrderIso.dualDual D).symm.toOrderEmbedding⟩
  · rcases h with h | h <;> obtain ⟨f⟩ := h
    · exact Or.inl (isCountryman_sumLex_of_orderEmbedding hD f)
    · exact Or.inr (isCountryman_sumLex_of_orderEmbedding hD.orderDual
        ((OrderIso.dualDual C).toOrderEmbedding.trans f.dual))

/-- The orientation lemma used to repair the proof of **Theorem 1.1**, as a proposition: for
all Countryman lines `C` and `D` in `Type u`, the lexicographic sum `C ⊕ D` or the
lexicographic sum `C ⊕ (−D)` is Countryman. By `isCountryman_sumLex_or_sumLex_orderDual_iff`
it is equivalent under `MA_ℵ₁` to the basis clause of Theorem 1.1. It is the input Moore's sketch
leaves implicit (see the module docstring). It is **not** a consequence of `MA_ℵ₁`
(Moore–Todorčević, arXiv:2610.05574, Remark 4.4; Polymeris, arXiv:2610.05582), so here it is an
explicit hypothesis. It holds under PFA (`countrymanOrientation_of_pfa`). -/
def CountrymanOrientation : Prop :=
  ∀ (C D : Type u) [LinearOrder C] [LinearOrder D], IsCountryman C → IsCountryman D →
    IsCountryman (C ⊕ₗ D) ∨ IsCountryman (C ⊕ₗ Dᵒᵈ)

/-- PFA implies the orientation lemma, via the PFA basis theorem of the MR package
(`theorem_1_3`: every Aronszajn line contains `C` or `−C`). -/
theorem countrymanOrientation_of_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) :
    CountrymanOrientation.{u} := fun _ _ _ _ hC hD ↦
  (isCountryman_sumLex_or_sumLex_orderDual_iff hPFA.martinsAxiom_aleph_one hD).mpr
    (Papers.martinez_ranero_wqo_aronszajn_lines_2011.theorem_1_3 hPFA hC hD.isAronszajnLine)

/-- **Theorem 1.1** (Moore 2009; `MA_ℵ₁`), the basis clause, **conditional on the orientation
lemma** `hO`: if `C` is a Countryman line, then `C` and `−C` form a two element basis for the
Countryman lines, i.e. every Countryman line `D` contains an isomorphic copy of `C` or of `−C`.
(Under `MA_ℵ₁` the hypothesis `hO` is equivalent to the conclusion for all pairs, see
`isCountryman_sumLex_or_sumLex_orderDual_iff`; so this records the reduction, not a proof of the
basis clause from `MA_ℵ₁` alone.) -/
theorem theorem_1_1_basis (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hO : CountrymanOrientation.{u})
    {C : Type u} [LinearOrder C] (hC : IsCountryman C) {D : Type u} [LinearOrder D]
    (hD : IsCountryman D) : Nonempty (C ↪o D) ∨ Nonempty (Cᵒᵈ ↪o D) :=
  (isCountryman_sumLex_or_sumLex_orderDual_iff hMA hD).mp (hO C D hC hD)

/-- The core of **Theorem 1.1** (Moore 2009; `MA_ℵ₁`): if `A` and `C` are `ℵ₁`-dense non
stationary Countryman lines and `C` is isomorphic to a suborder of `A`, then `A` and `C` are
isomorphic. (Moore: Lemma 3.6 makes `Q` c.c.c., Lemma 3.10 gives the dense sets `D_α`, `R_β`, and
`MA_ℵ₁` gives a filter meeting them, whose union is an isomorphism.) -/
theorem theorem_1_1_of_orderEmbedding
    (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {A C : Type u} [LinearOrder A] [LinearOrder C]
    (hA : IsCountryman A) (hAd : IsAleph1Dense A) (hAns : IsNonStationary A)
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C)
    (f : C ↪o A) : Nonempty (A ≃o C) := by
  have hA' : Order.IsAronszajnLine A := hA.isAronszajnLine
  have hC' : Order.IsAronszajnLine C := hC.isAronszajnLine
  obtain ⟨ιA⟩ := Minimality.nonempty_equiv_omega1 hA.mk_eq_aleph_one
  obtain ⟨ιC⟩ := Minimality.nonempty_equiv_omega1 hC.mk_eq_aleph_one
  -- Lemma 3.10, range half: a club `E₀` below which every `R_c` is dense
  obtain ⟨E₀, hE₀, hE₀R⟩ := lemma_3_10_range hA' hC' ιA ιC hAns hAd
  obtain ⟨Dfil, hfc, hfm, hfl, hfu, hcomp⟩ := hCns
  obtain ⟨K, hKcov, hKch⟩ := hA.exists_isChain
  -- the club of the MR package's proof of `embed_of_countryman`, shrunk into `E₀`
  have hE₀m : Minimality.ClubMany fun ε ↦ ε ∈ E₀ := ⟨E₀, hE₀, fun _ h ↦ h⟩
  obtain ⟨E, hE, hEP⟩ :=
    ((Minimality.clubMany_isGood ιA ιC Dfil hA' hC' hCd hfc hfm hfl hfu).and
      ((Minimality.clubMany_coherent hC' ιA ιC f).and
        ((Minimality.clubMany_forall_nat fun m ↦
          Minimality.clubMany_chain_iff hA' ιA (hKch m)).and hE₀m))).exists_club
  have hEW : ∀ ε ∈ E, Minimality.IsGood ιA ιC Dfil ε := fun ε hε ↦ (hEP hε).1
  have hyp : Minimality.CCCHyp ιA ιC E f K :=
    { aronszajnA := hA'
      aronszajnD := hC'
      club := hE
      not_isMin := fun ε hε ↦ (hEW ε hε).not_isMin
      cover := hKcov
      chain := hKch
      chain_delta := fun ε hε m ↦ (hEP hε).2.2.1 m
      coherent := fun ε hε ↦ (hEP hε).2.1 }
  have hEE₀ : E ⊆ E₀ := fun ε hε ↦ (hEP hε).2.2.2
  -- Moore's dense sets `D_a` and `R_c`, indexed by `A ⊕ C`
  let 𝒟 : Set (Set (Minimality.RespCond ιA ιC E)) :=
    Set.range fun s : A ⊕ C ↦ Sum.elim (Minimality.domSet ιA ιC E) (rangeSet ιA ιC E) s
  have h𝒟 : ∀ D ∈ 𝒟, Order.IsDenseSet D := by
    rintro _ ⟨s | s, rfl⟩
    · exact Minimality.isDenseSet_domSet hE hEW hcomp hCd s
    · exact hE₀R E hEE₀ hE s
  have hcard : Cardinal.mk 𝒟 ≤ Cardinal.aleph 1 := by
    refine Cardinal.mk_range_le.trans ?_
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, hA.mk_eq_aleph_one,
      hC.mk_eq_aleph_one, Cardinal.add_eq_self (Cardinal.aleph0_le_aleph 1)]
  obtain ⟨G, hG⟩ := Cardinal.martinsAxiom_iff.mp hMA _ (Minimality.hasCCC hyp) 𝒟 h𝒟 hcard
  -- read off a strictly increasing surjection `A → C` from the generic filter
  have hdom : ∀ a, ∃ q ∈ (G : Set (Minimality.RespCond ιA ιC E)), ∃ c, (a, c) ∈ q.graph :=
    fun a ↦ by
      obtain ⟨q, hq, hqG⟩ := hG _ ⟨Sum.inl a, rfl⟩
      exact ⟨q, hqG, hq⟩
  have hran : ∀ c, ∃ q ∈ (G : Set (Minimality.RespCond ιA ιC E)), ∃ a, (a, c) ∈ q.graph :=
    fun c ↦ by
      obtain ⟨q, hq, hqG⟩ := hG _ ⟨Sum.inr c, rfl⟩
      exact ⟨q, hqG, hq⟩
  choose q hqG g hg using hdom
  -- two pairs lying in conditions of `G` lie in one condition
  have hcomm : ∀ {r r' : Minimality.RespCond ιA ιC E}, r ∈ (G : Set _) → r' ∈ (G : Set _) →
      ∀ {p p' : A × C}, p ∈ r.graph → p' ∈ r'.graph →
        ∃ s : Minimality.RespCond ιA ιC E, p ∈ s.graph ∧ p' ∈ s.graph := by
    intro r r' hr hr' p p' hp hp'
    obtain ⟨s, hs, hs'⟩ := Order.compatible_iff.mp (Order.PFilter.compatible_of_mem hr hr')
    exact ⟨s, Minimality.RespCond.le_iff.mp hs hp, Minimality.RespCond.le_iff.mp hs' hp'⟩
  have hmono : StrictMono g := by
    intro a a' haa'
    obtain ⟨s, h1, h2⟩ := hcomm (hqG a) (hqG a') (hg a) (hg a')
    exact (s.orderCond _ h1 _ h2).mp haa'
  have hsurj : Function.Surjective g := by
    intro c
    obtain ⟨r, hrG, a, ha⟩ := hran c
    obtain ⟨s, h1, h2⟩ := hcomm (hqG a) hrG (hg a) ha
    exact ⟨a, s.orderCond.eq_of_eq h1 h2 rfl⟩
  exact ⟨StrictMono.orderIsoOfSurjective g hmono hsurj⟩

section Dual

variable {C : Type u} [LinearOrder C]

omit [LinearOrder C] in
/-- A countable preimage under `OrderDual.ofDual` comes from a countable set. -/
theorem countable_of_preimage_ofDual {S : Set C} (h : (OrderDual.ofDual ⁻¹' S).Countable) :
    S.Countable := by
  have := h.image OrderDual.ofDual
  rwa [Set.image_preimage_eq S OrderDual.ofDual.surjective] at this

/-- The reverse of an `ℵ₁`-dense line is `ℵ₁`-dense. -/
theorem isAleph1Dense_orderDual (hC : IsAleph1Dense C) : IsAleph1Dense Cᵒᵈ := by
  obtain ⟨h0, h1, h2, h3⟩ := hC
  refine ⟨inferInstanceAs (Uncountable C), fun a b hab h ↦ ?_, fun b h ↦ ?_, fun a h ↦ ?_⟩
  · rw [← OrderDual.toDual_ofDual a, ← OrderDual.toDual_ofDual b, Set.Ioo_toDual] at h
    exact h1 _ _ hab (countable_of_preimage_ofDual h)
  · rw [← OrderDual.toDual_ofDual b, Set.Iio_toDual] at h
    exact h3 _ (countable_of_preimage_ofDual h)
  · rw [← OrderDual.toDual_ofDual a, Set.Ioi_toDual] at h
    exact h2 _ (countable_of_preimage_ofDual h)

/-- The convex component of a point in a set does not depend on the orientation of the line. -/
theorem ordConnectedComponent_orderDual (S : Set C) (x : C) :
    Set.ordConnectedComponent (α := Cᵒᵈ) (OrderDual.ofDual ⁻¹' S) (OrderDual.toDual x) =
      OrderDual.ofDual ⁻¹' Set.ordConnectedComponent S x := by
  ext y
  rw [Set.mem_preimage, Set.mem_ordConnectedComponent, Set.mem_ordConnectedComponent,
    ← OrderDual.toDual_ofDual y, Set.uIcc_toDual, OrderDual.ofDual_toDual]
  exact Set.preimage_subset_preimage_iff (by simp [OrderDual.ofDual.surjective.range_eq])

/-- The reverse of a non stationary line is non stationary (with the same filtration). -/
theorem isNonStationary_orderDual (hC : IsNonStationary C) : IsNonStationary Cᵒᵈ := by
  obtain ⟨Dfil, hfc, hfm, hfl, hfu, hcomp⟩ := hC
  refine ⟨fun ξ ↦ OrderDual.ofDual ⁻¹' Dfil ξ, hfc, fun ξ η h ↦ Set.preimage_mono (hfm h),
    fun l hl ↦ by simp [hfl l hl], by rw [← Set.preimage_iUnion, hfu]; rfl, fun ξ x hx ↦ ?_⟩
  have hcomp' := hcomp ξ (OrderDual.ofDual x) hx
  rw [← OrderDual.toDual_ofDual x, ← Set.preimage_compl, ordConnectedComponent_orderDual]
  refine ⟨fun ⟨m, hm⟩ ↦ hcomp'.2 ⟨OrderDual.ofDual m, ?_⟩,
    fun ⟨m, hm⟩ ↦ hcomp'.1 ⟨OrderDual.ofDual m, ?_⟩⟩
  · exact ⟨hm.1, fun z hz ↦ hm.2 (show OrderDual.toDual z ∈ _ from hz)⟩
  · exact ⟨hm.1, fun z hz ↦ hm.2 (show OrderDual.toDual z ∈ _ from hz)⟩

end Dual

/-- **Theorem 1.1** (Moore 2009; `MA_ℵ₁`), **conditional on the orientation lemma** `hO`: every
two `ℵ₁`-dense non stationary Countryman lines are either isomorphic or reverse isomorphic. -/
theorem theorem_1_1 (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hO : CountrymanOrientation.{u})
    {A C : Type u} [LinearOrder A] [LinearOrder C]
    (hA : IsCountryman A) (hAd : IsAleph1Dense A) (hAns : IsNonStationary A)
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C) :
    Nonempty (A ≃o C) ∨ Nonempty (A ≃o Cᵒᵈ) := by
  rcases theorem_1_1_basis hMA hO hC hA with h | h <;> obtain ⟨f⟩ := h
  · exact Or.inl (theorem_1_1_of_orderEmbedding hMA hA hAd hAns hC hCd hCns f)
  · exact Or.inr (theorem_1_1_of_orderEmbedding hMA hA hAd hAns hC.orderDual
      (isAleph1Dense_orderDual hCd) (isNonStationary_orderDual hCns) f)

/-- **Theorem 1.1** under PFA (unconditional): every two `ℵ₁`-dense non stationary Countryman
lines are either isomorphic or reverse isomorphic. -/
theorem theorem_1_1_of_pfa (hPFA : Forcing.ProperForcingAxiom.{u})
    {A C : Type u} [LinearOrder A] [LinearOrder C]
    (hA : IsCountryman A) (hAd : IsAleph1Dense A) (hAns : IsNonStationary A)
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C) :
    Nonempty (A ≃o C) ∨ Nonempty (A ≃o Cᵒᵈ) :=
  theorem_1_1 hPFA.martinsAxiom_aleph_one (countrymanOrientation_of_pfa hPFA) hA hAd hAns hC hCd
    hCns

end Moore2009
