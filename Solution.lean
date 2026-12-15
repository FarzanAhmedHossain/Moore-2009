/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import ChallengeDeps
import Bridge
import Moore2009.Thm11
import Moore2009.Thm13
import Moore2009.ClubIso.WeakStd
import Moore2009.ClubIso.StdPFA
import Moore2009.Lemma311
import Moore2009.NoSouslin
import Moore2009.NoKurepa
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.NonStationary
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate.PhiPFA
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.CountrymanExistence

/-!
# Solution

Untrusted. The statements of `Challenge.lean`, verbatim, each proved by delegating to the
`Moore2009` library of this repository or to the Martinez-Ranero package
(`Papers.martinez_ranero_wqo_aronszajn_lines_2011`, the "MR package"):

* `countryman_iso_of_embedding_of_MA` ← `Moore2009.theorem_1_1_of_orderEmbedding` (Thm11.lean);
* `countryman_basis_of_MA_clubIso` ← `Moore2009.theorem_1_1_basis_clubIso` (ClubIso/Main.lean)
  and `Moore2009.clubIsoHyp_of_std` (ClubIso/Std.lean);
* `countryman_iso_or_reverse_of_MA_clubIso` ← `Moore2009.theorem_1_1_stdClubIso`
  (ClubIso/WeakStd.lean);
* `countryman_iso_or_reverse_of_PFA` ← `Moore2009.theorem_1_1_of_pfa` (Thm11.lean);
* `normal_aronszajn_trees_clubIso_of_PFA` ← `Moore2009.stdClubIsoHyp_of_pfa`
  (ClubIso/StdPFA.lean);
* `countryman_lexSquare_iso_of_MA` ← `Moore2009.lemma_3_11_iso` (Lemma311.lean);
* `non_countryman_contains_countryman_and_reverse` ← `Moore2009.theorem_1_3` (Thm13.lean);
* `aronszajn_has_aleph1Dense_nonStationary` ← MR `Univ.exists_aleph1Dense_nonStationary`;
* `exists_aleph1Dense_nonStationary_countryman` ← MR `exists_isCountryman` (Shelah's theorem, via
  Todorčević's construction), Fact 2.3 and `IsCountryman.of_orderEmbedding`;
* `countryman_no_souslin_suborder` ← `Moore2009.fact_2_4` (NoSouslin.lean);
* `no_kurepa_tree_of_PFA` ← `Moore2009.not_isKurepaTree` (NoKurepa.lean) applied to MR
  `Univ.phiPFA` (the conclusion of Theorem 4.2 under `PFA`).

The translation between the definitions of `ChallengeDeps.lean` and the library ones is in
`Bridge.lean`.
-/

@[expose] public section

universe u

open UniversalAronszajn

/-- **Moore 2009, Theorem 1.1, isomorphism half** (`MA(ℵ₁)`; a weakening of the printed
statement, with the embedding as a hypothesis): if `A` and `C` are `ℵ₁`-dense non-stationary
Countryman lines and `C` order-embeds into `A`, then `A` and `C` are order-isomorphic. -/
theorem countryman_iso_of_embedding_of_MA (hMA : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {A C : Type u} [LinearOrder A] [LinearOrder C]
    (hA : IsCountryman A) (hAd : IsAleph1Dense A) (hAns : IsNonStationary A)
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C)
    (hCA : Nonempty (C ↪o A)) : Nonempty (A ≃o C) :=
  hCA.elim fun f ↦ Moore2009.theorem_1_1_of_orderEmbedding (Bridge.martinsAxiom hMA) hA hAd hAns
    hC hCd hCns f

/-- **Moore 2009, Theorem 1.1, basis clause, corrected** (`MA(ℵ₁)` and club isomorphism of
normal Aronszajn trees): for Countryman lines `C` and `D`, `C` or its reverse `C*` order-embeds
into `D`. (As printed, from `MA(ℵ₁)` alone, it is consistently false; see the README.) -/
theorem countryman_basis_of_MA_clubIso (hMA : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hCI : StdClubIsoHyp.{u}) {C D : Type u} [LinearOrder C] [LinearOrder D]
    (hC : IsCountryman C) (hD : IsCountryman D) :
    Nonempty (C ↪o D) ∨ Nonempty (Cᵒᵈ ↪o D) :=
  Moore2009.theorem_1_1_basis_clubIso (Bridge.martinsAxiom hMA)
    (Moore2009.clubIsoHyp_of_std (Bridge.stdClubIsoHyp_iff.1 hCI)) hC hD

/-- **Moore 2009, Theorem 1.1, corrected** (`MA(ℵ₁)` and club isomorphism of normal Aronszajn
trees): any two `ℵ₁`-dense non-stationary Countryman lines are isomorphic or reverse
isomorphic. -/
theorem countryman_iso_or_reverse_of_MA_clubIso
    (hMA : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) (hCI : StdClubIsoHyp.{u})
    {A C : Type u} [LinearOrder A] [LinearOrder C]
    (hA : IsCountryman A) (hAd : IsAleph1Dense A) (hAns : IsNonStationary A)
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C) :
    Nonempty (A ≃o C) ∨ Nonempty (A ≃o Cᵒᵈ) :=
  Moore2009.theorem_1_1_stdClubIso (Bridge.martinsAxiom hMA) (Bridge.stdClubIsoHyp_iff.1 hCI) hA hAd
    hAns hC hCd hCns

/-- **Moore 2009, Theorem 1.1 under `PFA`** (the printed hypothesis `MA(ℵ₁)` replaced by the
stronger `PFA`): any two `ℵ₁`-dense non-stationary Countryman lines are isomorphic or reverse
isomorphic. -/
theorem countryman_iso_or_reverse_of_PFA (hPFA : ProperForcingAxiom.{u})
    {A C : Type u} [LinearOrder A] [LinearOrder C]
    (hA : IsCountryman A) (hAd : IsAleph1Dense A) (hAns : IsNonStationary A)
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C) :
    Nonempty (A ≃o C) ∨ Nonempty (A ≃o Cᵒᵈ) :=
  Moore2009.theorem_1_1_of_pfa (Bridge.properForcingAxiom hPFA) hA hAd hAns hC hCd hCns

/-- **Club isomorphism of normal Aronszajn trees under `PFA`** (not a result of Moore 2009; the
hypothesis of the corrected Theorem 1.1, classically known to follow from `PFA`): any two normal
Aronszajn trees are club isomorphic. -/
theorem normal_aronszajn_trees_clubIso_of_PFA (hPFA : ProperForcingAxiom.{u})
    (T T' : Type u) [PartialOrder T] [PartialOrder T'] (hT : IsAronszajnTree T)
    (hTn : IsNormalTree T) (hT' : IsAronszajnTree T') (hT'n : IsNormalTree T') :
    ClubIsomorphic T T' :=
  Bridge.stdClubIsoHyp_iff.2 (Moore2009.stdClubIsoHyp_of_pfa (Bridge.properForcingAxiom hPFA))
    T T' hT hTn hT' hT'n

/-- **Ingredient of the repair of Moore 2009, Lemma 3.11** (`MA(ℵ₁)`): an `ℵ₁`-dense
non-stationary Countryman line `C` is order-isomorphic to its lexicographic square `C ×ₗ C`.
This is not Lemma 3.11 itself: that lemma is about every Countryman line and asserts the
existence of a suborder `C₀ ⊆ C`; its general case is not formalized (see the README). -/
theorem countryman_lexSquare_iso_of_MA (hMA : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {C : Type u} [LinearOrder C] (hC : IsCountryman C) (hCd : IsAleph1Dense C)
    (hCns : IsNonStationary C) : Nonempty (C ×ₗ C ≃o C) :=
  Moore2009.lemma_3_11_iso (Bridge.martinsAxiom hMA) hC hCd hCns

/-- **Moore 2009, Theorem 1.3** (`PFA`): an Aronszajn line that is not Countryman contains copies
of both `C` and `C*`, for every Countryman line `C`. -/
theorem non_countryman_contains_countryman_and_reverse (hPFA : ProperForcingAxiom.{u})
    {A : Type u} [LinearOrder A] (hA : IsAronszajnLine A) (hnot : ¬ IsCountryman A)
    {C : Type u} [LinearOrder C] (hC : IsCountryman C) :
    Nonempty (C ↪o A) ∧ Nonempty (Cᵒᵈ ↪o A) :=
  Moore2009.theorem_1_3 (Bridge.properForcingAxiom hPFA) hA hnot hC

/-- **Moore 2009, Fact 2.3** (ZFC): every Aronszajn line has an uncountable suborder that is
`ℵ₁`-dense and non-stationary. -/
theorem aronszajn_has_aleph1Dense_nonStationary {A : Type u} [LinearOrder A]
    (hA : IsAronszajnLine A) :
    ∃ S : Set A, ¬ S.Countable ∧ IsAleph1Dense S ∧ IsNonStationary S :=
  Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.exists_aleph1Dense_nonStationary hA

/-- **Satisfiability of the hypotheses of Theorem 1.1** (ZFC): there is an `ℵ₁`-dense
non-stationary Countryman line. -/
theorem exists_aleph1Dense_nonStationary_countryman :
    ∃ (C : Type u) (_ : LinearOrder C), IsCountryman C ∧ IsAleph1Dense C ∧
      IsNonStationary C := by
  obtain ⟨C, _, hC⟩ := Papers.martinez_ranero_wqo_aronszajn_lines_2011.exists_isCountryman.{u}
  obtain ⟨S, hS, hSd, hSns⟩ :=
    Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.exists_aleph1Dense_nonStationary
      hC.isAronszajnLine
  have hSu : Uncountable S := hSd.1
  exact ⟨S, inferInstance, hC.of_orderEmbedding (OrderEmbedding.subtype _) hSu, hSd, hSns⟩

/-- **Moore 2009, Fact 2.4** (ZFC): a Countryman line contains no Souslin suborder. -/
theorem countryman_no_souslin_suborder {C : Type u} [LinearOrder C] (hC : IsCountryman C) :
    ¬ HasSouslinSuborder C :=
  Moore2009.fact_2_4 hC

/-- **No Kurepa trees under `PFA`** (classical, due to Baumgartner). Proved from the remark in
Moore 2009, §6, that the conclusion of Theorem 4.2 rules out Kurepa trees (a ZFC implication),
and Theorem 4.2 under `PFA`; the remark itself is not stated here. -/
theorem no_kurepa_tree_of_PFA (hPFA : ProperForcingAxiom.{u}) (T : Type u) [PartialOrder T] :
    ¬ IsKurepaTree T :=
  Moore2009.not_isKurepaTree
    (fun β _ T hT F hF ↦
      Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.phiPFA
        (Bridge.properForcingAxiom hPFA) β T hT F hF)
    T
