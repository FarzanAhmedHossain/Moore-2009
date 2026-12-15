/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.Defs
public import Moore2009.Thm11
public import Moore2009.Thm13
public import Moore2009.NoSouslin
public import Moore2009.CountrymanPowers
public import Moore2009.Lemma34
public import Moore2009.Q0
public import Moore2009.Lemma310
public import Moore2009.Lemma311
public import Moore2009.NoKurepa
public import Moore2009.Bookkeeping
public import Moore2009.ClubIso.Main
public import Moore2009.ClubIso.WeakStd
public import Moore2009.ClubIso.StdPFA
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Moore
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Main
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Thm45
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Main
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.LineTree
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.ChainClub
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.NonStationary
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.EmbedOfH.Main
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.KGate.PhiPFA
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Universality.PerpCover
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Universality.Oriented
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN.Main

/-!
# J. T. Moore, *A universal Aronszajn line* (2009): index of the formalization

J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), no. 1, 121–131.

Importing this module imports the whole formalization. It lists every definition, fact, lemma,
theorem, claim and remark of the paper, in the order of the paper, and for each one either
* restates it, with a one-line proof from the Martinez-Ranero package
  (`Papers.martinez_ranero_wqo_aronszajn_lines_2011`, "the MR package"; its `Univ/` directory is a
  complete development of Moore 2009), or
* points to the file of `Moore2009/` where it is stated and proved (with any correction or
  change of reading noted at the item), or
* explains why it is replaced (arguments in generic extensions) or not applicable
  (metamathematical remarks, open questions), or
* marks it **PARTIAL**, saying exactly which part is proved and which is not.

Everything in the import closure of this module is free of `sorry`. The orientation lemma
behind Theorem 1.1 is consistently false under `MA_ℵ₁` (see the Theorem 1.1 entry), so Theorem
1.1 as printed is not provable; it is proved from `MA_ℵ₁` plus club isomorphism of normal
Aronszajn trees (`Moore2009.ClubIsoHyp`, `Moore2009.theorem_1_1_clubIso`; the textbook form of
the hypothesis implies `ClubIsoHyp` by `Moore2009.clubIsoHyp_of_std`), and also from `MA_ℵ₁` plus
the weaker (2′) of Krueger–Martinez Mendoza (`Moore2009.theorem_1_1_clubIso2`).

## Conventions (bridges to the MR package and PaperLib)

* *Aronszajn line*: PaperLib's `Order.IsAronszajnLine` (uncountable, no copy of `ω₁`, `ω₁*` or of
  an uncountable set of reals). Moore says "no uncountable separable suborder"; for lines without
  `ω₁` and `ω₁*` the two are equivalent (standard).
* *Countryman*: the MR package's `IsCountryman` (uncountable, and the square is covered by
  countably many chains of the product order; these chains are Moore's non decreasing relations).
* *PFA* is `Forcing.ProperForcingAxiom.{u}` and `MA_ℵ₁` is
  `Cardinal.MartinsAxiom (Cardinal.aleph 1)`, both for posets in `Type u`; all lines live in
  `Type u`.
* Moore puts his lines on the set `ω₁`. We keep a line `A` as a type and use an enumeration
  `ιA : A ≃ Omega1`; `Univ.deltaA ιA` is Moore's `Δ_A`.
* Trees in §4 and §6 are the MR package's trees of sequences `T ⊆ β^{<ω₁}` (`Univ.Node β`), with
  `β` countable; the paper only applies §4 to `T_A ⊆ 2^{<ω₁}`.
-/

@[expose] public section

universe u

namespace Moore2009

open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

/-! ## Abstract

* "`η_C` is the direct limit of the finite lexicographic products `C × (−C) × … × (±C)`":
  *reformulated* (`ζ_C^N` form): see `Moore2009/Bookkeeping.lean` (`etaLevel`, `etaLevel_mono`,
  `iUnion_etaLevel`, `exists_etaLevel_orderIso`). The levels are `ζ_C^N = (−C ⊕ {0} ⊕ C)^N`, as
  in the paper's own definition of `η_C`; no statement relates them to the products of `±C`
  named in the abstract. -/

/-! ## §1 Introduction

* *Definition* (Aronszajn line): PaperLib's `Order.IsAronszajnLine` (see Conventions).
* *Remark* "PFA is a strong Baire category assumption due to Baumgartner" and "the results hold in
  Woodin's model for the failure of CH": not mathematical claims about the objects of the paper;
  not formalized (N/A). -/

/-- §1: PFA extends `MA_ℵ₁`. -/
theorem martinsAxiom_of_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) :
    Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}) :=
  hPFA.martinsAxiom_aleph_one

/-- §1, citing [10] (PFA): the Aronszajn lines have a two element basis: for a Countryman line `C`,
every Aronszajn line contains a copy of `C` or of `−C`. -/
theorem two_element_basis (hPFA : Forcing.ProperForcingAxiom.{u}) {C : Type u} [LinearOrder C]
    (hC : IsCountryman C) {A : Type u} [LinearOrder A] (hA : Order.IsAronszajnLine A) :
    Nonempty (C ↪o A) ∨ Nonempty (Cᵒᵈ ↪o A) :=
  Papers.martinez_ranero_wqo_aronszajn_lines_2011.theorem_1_3 hPFA hC hA

/-- §1, *Definition*: Countryman lines are the MR package's `IsCountryman` (see Conventions).
§1, Shelah [12] (ZFC): Countryman lines exist. -/
theorem exists_countryman : ∃ (C : Type u) (_ : LinearOrder C), IsCountryman C :=
  exists_isCountryman

/-- §1 (ZFC): every Countryman line is Aronszajn. -/
theorem isAronszajnLine_of_isCountryman {C : Type u} [LinearOrder C] (hC : IsCountryman C) :
    Order.IsAronszajnLine C :=
  hC.isAronszajnLine

/-- §1 (ZFC): no uncountable linear order embeds into both `C` and `−C`, for `C` Countryman. -/
theorem countable_of_embeds_both {C : Type u} [LinearOrder C] (hC : IsCountryman C)
    {X : Type u} [LinearOrder X] (f : X ↪o C) (g : X ↪o Cᵒᵈ) : Countable X :=
  hC.countable_of_orderEmbedding_of_orderEmbedding_orderDual f g

/-! * §1 (ZFC): "the Aronszajn lines cannot have a single element basis": see
  `Moore2009/Bookkeeping.lean` (`not_exists_one_element_basis`).
* §1, remark "Theorem 1.1 is a strong form of [21, 2.1.12]": a citation (N/A).
* **Theorem 1.1** (`MA_ℵ₁`), **proved-corrected** (erratum): see `Moore2009/Thm11.lean`. Moore's
  sketch has an orientation gap (Lemma 3.6 needs `C ↪o A`; nothing supplies it), and the printed
  statement is consistently false under `MA_ℵ₁` (Moore–Todorčević, arXiv:2610.05574, Theorem
  4.3(2), Remark 4.4; Polymeris, arXiv:2610.05582, Theorem A).
  - Proved from `MA_ℵ₁` alone: `theorem_1_1_of_orderEmbedding` (the isomorphism, given
    `C ↪o A`).
  - Proved from `MA_ℵ₁` plus the orientation lemma `hO : CountrymanOrientation` (for Countryman
    `C`, `D`: `C ⊕ D` or `C ⊕ (−D)` is Countryman): `theorem_1_1` and `theorem_1_1_basis`.
    Under `MA_ℵ₁` the orientation lemma is equivalent to the basis clause
    (`isCountryman_sumLex_or_sumLex_orderDual_iff`). It was claimed in *Walks on ordinals*
    2.1.13 but does not follow from `MA_ℵ₁` (references above).
  - Proved from `MA_ℵ₁` plus club isomorphism of normal Aronszajn trees (the corrected
    hypothesis, named by Polymeris, footnote 2, and Krueger–Martinez Mendoza, arXiv:2607.23757,
    footnote 4), in `Moore2009/ClubIso/Main.lean`: the hypothesis is `ClubIsoHyp`;
    `countrymanOrientation_of_ma_clubIso` gives the orientation lemma, and
    `theorem_1_1_basis_clubIso`, `theorem_1_1_clubIso` give Theorem 1.1 (both clauses).
    `clubIsoHyp_of_pfa`: PFA implies `ClubIsoHyp`; `clubIsoHyp_iff`: it is equivalent to club
    isomorphism of any two pruned Aronszajn trees `S, T ⊆ 2^{<ω₁}`.
    Fidelity (`Moore2009/ClubIso/Abstract.lean`, `Std.lean`): `StdClubIsoHyp` is the textbook
    statement for abstract trees (with `IsNormalTree`, `IsAronszajnTree`, `ClubIsomorphic`;
    variants `StdClubIsoHypInf`, `StdClubIsoHypKMM` for the other normality conventions), and
    `clubIsoHyp_of_std` (also `clubIsoHyp_of_stdInf`, `clubIsoHyp_of_stdKMM`) proves that it
    implies `ClubIsoHyp`; `theorem_1_1_stdClubIso` (in `WeakStd.lean`) is Theorem 1.1 from
    `MA_ℵ₁` and `StdClubIsoHyp`. `stdClubIsoHyp_of_pfa` (`StdPFA.lean`): PFA implies
    `StdClubIsoHyp`; also `stdClubIsoHypKMM_of_pfa`, `stdClubIsoHypInf_of_pfa`.
  - Proved from `MA_ℵ₁` plus the weaker (2′) of Krueger–Martinez Mendoza (any two normal
    Aronszajn trees contain normal downwards closed subtrees which are club isomorphic), a
    strengthening made in this formalization (not stated in the literature for Theorem 1.1), in
    `Moore2009/ClubIso/Weak.lean`, `WeakStd.lean`: the hypothesis is `ClubIsoHyp2`
    (`clubIsoHyp2_of_clubIsoHyp`; abstract forms: `StdClubIsoHyp2KMM` is (2′) verbatim,
    `StdClubIsoHyp2`, `StdClubIsoHyp2Inf` variants, with `clubIsoHyp2_of_std2Inf`);
    `countrymanOrientation_of_ma_clubIso2`, `theorem_1_1_basis_clubIso2`,
    `theorem_1_1_clubIso2`, `theorem_1_1_stdClubIso2`. PFA implies the abstract (2′) forms:
    `stdClubIsoHyp2_of_pfa`, `stdClubIsoHyp2KMM_of_pfa`, `stdClubIsoHyp2Inf_of_pfa`.
  - Proved under PFA, unconditionally: `countrymanOrientation_of_pfa`, `theorem_1_1_of_pfa`.
* Footnote 1: without "non stationary" Theorem 1.1 fails (Baumgartner [2]): a result of another
  paper, not formalized (N/A).
* *Definition* of `ζ_C = −C ⊕ {0} ⊕ C` and `η_C` (eventually-`0` sequences of `ζ_C^ω`, lexicographic
  order): the MR package's `MooreZeta C` and `MooreEta C` (`MooreEta.lt_iff`). -/

/-- **Theorem 1.2** (Moore 2009; PFA): every Aronszajn line is isomorphic to a suborder of `η_C`. -/
theorem theorem_1_2 (hPFA : Forcing.ProperForcingAxiom.{u}) {C : Type u} [LinearOrder C]
    (hC : IsCountryman C) {A : Type u} [LinearOrder A] (hA : Order.IsAronszajnLine A) :
    Nonempty (A ↪o MooreEta C) :=
  Univ.mooreUniversality hPFA C hC A hA

/-- §1, implicit in Theorem 1.2 (ZFC): `η_C` is itself an Aronszajn line. -/
theorem isAronszajnLine_mooreEta {C : Type u} [LinearOrder C] (hC : IsCountryman C) :
    Order.IsAronszajnLine (MooreEta C) :=
  hC.isAronszajnLine_mooreEta

/-! * §1, remark on the analogy `(ℕ, −ℕ, η) ~ (C, −C, η_C)`: informal (N/A); see also §6.
* **Theorem 1.3** (PFA): see `Moore2009/Thm13.lean` (`theorem_1_3`, `theorem_1_3_some`,
  `theorem_1_3_iff`). -/

/-! ## §2 Preliminary analysis -/

/-- §2 (ZFC): every Aronszajn line has cardinality `ℵ₁` (so it can be put on `ω₁`). -/
theorem mk_eq_aleph_one {A : Type u} [LinearOrder A] (hA : Order.IsAronszajnLine A) :
    Cardinal.mk A = Cardinal.aleph 1 :=
  Papers.martinez_ranero_wqo_aronszajn_lines_2011.IsAronszajnLine.mk_eq_aleph_one hA

/-- §2 (ZFC): `α ↦ a_α` is order preserving into `(2^{ω₁}, lex)`: for `x < y` in `A`, the
characteristic sequences `a_x`, `a_y` (here `Univ.lineSeq ι x η`, truncated at any `η`
beyond `Δ_A(x, y)`) first differ at `Δ_A(x, y)`, where `a_x` is smaller. -/
theorem firstDiffLt_charSeq {A : Type u} [LinearOrder A] {ι : A ≃ Omega1.{u}} {x y : A}
    (hxy : x < y) {η η' : Omega1.{u}} (hη : deltaA ι x y < η) (hη' : deltaA ι x y < η') :
    Order.EndExtensionLex.FirstDiffLt (lineSeq ι x η) (lineSeq ι y η') :=
  firstDiffLt_lineSeq hxy hη hη'

/-- **Fact 2.1** (Moore 2009; ZFC): if `α ≤ α' < β' ≤ β` then `Δ_A(α, β) ≤ Δ_A(α', β')`. -/
theorem fact_2_1 {A : Type u} [LinearOrder A] (ι : A ≃ Omega1.{u}) {x x' y' y : A} (hx : x ≤ x')
    (hxy : x' < y') (hy : y' ≤ y) : deltaA ι x y ≤ deltaA ι x' y' :=
  Minimality.deltaA_le_deltaA hx hxy hy

/-! * §2 (ZFC): elements of an Aronszajn line have countable cofinality and coinitiality: the
  MR package's `Univ.EmbedOfH.exists_countable_cofinal'`, `exists_countable_coinitial'`. -/

/-- **Fact 2.2** (Moore 2009; ZFC), corrected: there is a club `E ⊆ ω₁` with
`Δ_A(α, β) < min(E ∖ (min(α, β) + 1))` for `α ≠ β`. As printed (`< min(E ∖ α)`) the bound fails
when `α ∈ E`, since `Δ_A(α, β)` can equal `α`; the corrected bound is the one Moore uses for
`T_A`. -/
theorem fact_2_2 {A : Type u} [LinearOrder A] (ι : A ≃ Omega1.{u})
    (hA : Order.IsAronszajnLine A) :
    ∃ E, IsClub E ∧ ∀ x y, x ≠ y → deltaA ι x y < nextE E (min (ι x) (ι y)) :=
  exists_club_delta_lt ι hA

/-- §2, *definition* of `T_A` (ZFC): `T_A = {a_ξ ↾ η : η ≤ min(E ∖ (ξ + 1))}` (`Univ.lineTree ι E`)
is an Aronszajn tree, and `ξ ↦ a_ξ ↾ min(E ∖ (ξ + 1))` embeds `A` into `(T_A, ≤_lex)`. -/
theorem exists_lineTree' {A : Type u} [LinearOrder A] (ι : A ≃ Omega1.{u})
    (hA : Order.IsAronszajnLine A) :
    ∃ E, IsClub E ∧ (∀ x y, x ≠ y → deltaA ι x y < nextE E (min (ι x) (ι y))) ∧
      IsATree (lineTree ι E) ∧ StrictMono (lineNode ι E) :=
  exists_lineTree ι hA

/-! * §2, *definitions* of `ℵ₁`-dense and non stationary lines: the MR package's
  `Univ.IsAleph1Dense` and `Univ.IsNonStationary`. -/

/-- **Fact 2.3** (Moore 2009; ZFC): every Aronszajn line contains an `ℵ₁`-dense non stationary
suborder. -/
theorem fact_2_3 {A : Type u} [LinearOrder A] (hA : Order.IsAronszajnLine A) :
    ∃ S : Set A, ¬ S.Countable ∧ Univ.IsAleph1Dense S ∧ IsNonStationary S :=
  exists_aleph1Dense_nonStationary hA

/-! * **Fact 2.4** (ZFC) and its "equivalently": see `Moore2009/NoSouslin.lean` (`fact_2_4`,
  `fact_2_4_tree`, `fact_2_4_iff`). -/

/-! ## §3 When Aronszajn lines are Countryman

* Hypothesis (H): `Moore2009.HypH` (`Moore2009/Defs.lean`).
* "(H) implies that `A` does not contain a Souslin suborder": see `Moore2009/NoSouslin.lean`
  (`not_hasSouslinSuborder_of_hypH`).
* Remark after Definition 3.1, "`Q₀` fails the countable chain condition": `Moore2009/Q0.lean`
  (`not_ccc_Q0`, ZFC: an uncountable antichain of one-point maps).
* **Definition 3.1** (`Q₀`, order preserving finite partial maps under reverse inclusion) and
  **Definition 3.2** (respecting `δ`, respecting `E`): the MR package's
  `Univ.Minimality.OrderCond`, `Univ.Respects` and `Univ.Minimality.RespCond ιA ιC E` (the poset
  `Q` of the conditions respecting every element of `E`). Footnote 2 (`p ≤ q` means `p` is
  stronger) is the order of `RespCond`. -/

/-- **Lemma 3.3** (Moore 2009; ZFC): for a non decreasing relation `R ⊆ A²` there is a club `E`
such that for all pairs `(α, q α)`, `(β, q β)` in `R` with `α ≠ β`, `q α ≠ q β`, and `δ ∈ E`:
`Δ_A(α, β) < δ ↔ Δ_A(q α, q β) < δ`. (This covers every `q ∈ Q₀` with `q ⊆ R`.) -/
theorem lemma_3_3 {A : Type u} [LinearOrder A] (hA : Order.IsAronszajnLine A)
    (ι : A ≃ Omega1.{u}) (R : Set (A × A)) (hR : IsChain (· ≤ ·) R) :
    ∃ E, IsClub E ∧ ∀ δ ∈ E, ∀ p ∈ R, ∀ p' ∈ R, p.1 ≠ p'.1 → p.2 ≠ p'.2 →
      (deltaA ι p.1 p'.1 < δ ↔ deltaA ι p.2 p'.2 < δ) :=
  exists_club_respects_of_isChain hA ι R hR

/-! * *Standard form* (proof of Lemma 3.4), **Lemma 3.4** ((H)), the fact that `C^{2n}` is a
  countable union of non decreasing relations, **Definition 3.5** (fast enough clubs, elementary
  ordinals), the claim that `Q` is c.c.c., **Lemma 3.6**: see `Moore2009/Lemma34.lean` and
  `Moore2009/CountrymanPowers.lean`. **Erratum** (standard form): as printed, the claim that
  every uncountable sequence of disjoint conditions of `Q₀` has an uncountable subsequence in
  standard form is false (take `q_ξ = {(a_ξ, c_ξ), (a'_ξ, c'_ξ)}` with `Δ_A(a_ξ, a'_ξ)` bounded
  and `Δ_C(c_ξ, c'_ξ) ≥ ξ`: item (2) fails on every uncountable `Γ`). It holds for sequences
  that respect a club, the only case Moore uses (Lemma 3.4, proof of Lemma 3.7):
  `exists_isStandardForm` has the extra hypotheses `hE`, `hqE`. *Reading* (Definition 3.5):
  "disjoint elements of `Q₀`" is read as disjoint supports (`IsDisjointSeq`); under the
  disjoint-graphs reading "fast enough" would be a stronger property. Lemma 3.6 and the c.c.c.
  of `Q` are proved for the reading used. (The MR package proves the c.c.c. of `Q` for
  Countryman `A` directly: `Univ.Minimality.hasCCC`.)
* After Lemma 3.6, "if both `A` and `C` are Countryman, `MA_ℵ₁` and Lemma 3.10 give Theorem 1.1":
  see `Moore2009/Thm11.lean`, including the repair of the orientation step.
* Remark "Baumgartner's forcing for adding a club by finite conditions also gives fast clubs":
  an alternative proof method mentioned in passing; not formalized.
* **Lemma 3.7** ((H); a club of a σ-closed generic extension almost contained in every ground
  club is fast enough), **Remark 3.8** (collapsing `|P(ω₁) ∩ V|` to `ℵ₁` by σ-closed forcing gives
  such a club), the definition of *Δ-equivalent* sequences and **Claim 3.9** (uncountable
  sequences in `V[G]` have subsequences Δ-equivalent to ground model sequences) all quantify over
  generic extensions `V[G]`. PaperLib formalizes forcing axioms in poset/filter form only and has
  no semantics of generic extensions, so these statements cannot be expressed. Their role, to
  obtain under PFA an embedding of `A` into `C` from (H), is played by the MR package's
  `Univ.embedOfH` (restated below as `embed_of_hypH`), proved by one application of PFA to a
  poset with countable elementary submodels as side conditions (Abraham–Shelah style). The
  ground-model ingredient "every standard-form sequence has a fast enough club `E_q⃗`" is stated
  in `Moore2009/Lemma34.lean` (`exists_club_isFastEnoughFor`).
* **Lemma 3.10** (density): see `Moore2009/Lemma310.lean`, in ZFC form: there is a club `E₀`
  such that the sets `D_α`, `R_β` are dense for every club `E ⊆ E₀` (the form used for
  Theorem 1.1); Moore's exact club of elementary ordinals is not formalized.
* **Lemma 3.11** (`MA_ℵ₁`), **PARTIAL**: see `Moore2009/Lemma311.lean`.
  - As printed it is trivially true (`lemma_3_11_printed`, `C₀ = C`); the file states the
    form used in §5, `IsRoomyCopy` (our interpretation).
  - **Erratum**: Moore's proof gives only `C ×ₗ ℚ ↪o C` (`lemma_3_11_embedding`), with a
    surjectivity gap; `C ×ₗ ℚ ≃o C` is false for `ℵ₁`-dense `C`
    (`not_nonempty_lexProd_rat_orderIso`). The repair uses `C ×ₗ C ≃o C` (`lemma_3_11_iso`).
  - `lemma_3_11` is proved only for `C` that is also `ℵ₁`-dense and non stationary (added
    hypotheses `hCd`, `hCns`); for arbitrary Countryman `C` only the relativized form
    `lemma_3_11_suborder` (a roomy copy inside an uncountable suborder) is proved. The general
    case is not formalized: Fact 2.3 does not transfer the conclusion from a suborder to `C`.
* **Remark 3.12** (ZFC): `remark_3_12`, in the existential reading (for *some* Countryman `C`,
  namely `D ×ₗ ℚ`); the reading for a given `C` is not formalized. -/

/-- §3, the (H)-embedding step behind Theorem 1.3 (PFA), in the MR package's form
(`Univ.embedOfH`): if `A` is Aronszajn, `D` is an `ℵ₁`-dense non stationary Countryman line and
every uncountable suborder of `A` contains a copy of `D` (hypothesis (H)), then `A ↪o D`. -/
theorem embed_of_hypH (hPFA : Forcing.ProperForcingAxiom.{u}) {A D : Type u} [LinearOrder A]
    [LinearOrder D] (hA : Order.IsAronszajnLine A) (hD : IsCountryman D)
    (hDd : Univ.IsAleph1Dense D)
    (hDns : IsNonStationary D) (hH : HypH A D) : Nonempty (A ↪o D) :=
  embedOfH hPFA A D hA hD hDd hDns hH

/-! ## §4 Families of Aronszajn subtrees and PFA

* *Definition* of a subtree (uncountable, downward closed): the MR package's `Univ.IsSubtree`.
* **Definition 4.1** (predense; `F^⊥`), "`U ∩ V` uncountable, hence a subtree", "`F ∪ F^⊥` is
  predense", "`F ⊆ (F^⊥)^⊥`": see `Moore2009/Bookkeeping.lean`; `F^⊥` is `Univ.perp`.
* *Definition* of `±F` (subtrees lex-embeddable into `±C`): `Univ.orientedFamily T C` and
  `Univ.orientedFamily T Cᵒᵈ`. -/

/-- §4 (ZFC): `±F ⊆ ∓F^⊥`, first sign: `−F ⊆ (+F)^⊥`. -/
theorem orientedFamily_orderDual_subset_perp' {β : Type} [LinearOrder β] {C : Type u}
    [LinearOrder C] (hC : IsCountryman C) (T : Set (Node.{u} β)) :
    orientedFamily T Cᵒᵈ ⊆ perp T (orientedFamily T C) :=
  Universality.orientedFamily_orderDual_subset_perp hC T

/-- §4 (ZFC): `±F ⊆ ∓F^⊥`, second sign: `+F ⊆ (−F)^⊥` (the first sign for `−C`, transported
along `−(−C) ≃o C`). -/
theorem orientedFamily_subset_perp_orderDual' {β : Type} [LinearOrder β] {C : Type u}
    [LinearOrder C] (hC : IsCountryman C) (T : Set (Node.{u} β)) :
    orientedFamily T C ⊆ perp T (orientedFamily T Cᵒᵈ) := by
  have h := Universality.orientedFamily_orderDual_subset_perp hC.orderDual T
  rwa [Universality.orientedFamily_orderDual_orderDual] at h

/-- **Theorem 4.2** (Moore 2009, from [KLMV]; PFA), for Aronszajn trees of sequences `T ⊆ β^{<ω₁}`
with `β` countable: for every family `F` of subtrees of `T` there are `U_ξ ∈ F ∪ {∅}`,
`V_ξ ∈ F^⊥ ∪ {∅}` and a club `E` with (2)(a)/(b) (`Univ.PhiProp`). -/
theorem theorem_4_2 (hPFA : Forcing.ProperForcingAxiom.{u}) (β : Type) [Countable β]
    (T : Set (Node.{u} β)) (hT : IsATree T) (F : Set (Set (Node.{u} β)))
    (hF : ∀ U ∈ F, IsSubtree T U) : PhiProp T F :=
  phiPFA hPFA β T hT F hF

/-- **Theorem 4.3** (Moore 2009; PFA): if `F = (F^⊥)^⊥`, there are `U_ξ ∈ F ∪ F^⊥` and a club `E`
such that every `t ∈ T` of height `δ ∈ E` lies in some `U_ξ` with `ξ < δ`. -/
theorem theorem_4_3 (hPFA : Forcing.ProperForcingAxiom.{u}) {β : Type} [Countable β]
    {T : Set (Node.{u} β)} {F : Set (Set (Node.{u} β))} (hT : IsATree T)
    (hF : perp T (perp T F) = F) :
    ∃ (U : Omega1.{u} → Set (Node.{u} β)) (E : Set Omega1.{u}), IsClub E ∧
      (∀ ξ, U ξ ∈ F ∪ perp T F) ∧ ∀ t ∈ T, t.len ∈ E → ∃ ξ < t.len, t ∈ U ξ :=
  exists_cover_of_perp_perp phiPFA hPFA hT hF

/-- **Lemma 4.4** (Moore 2009; PFA): `(+F)^⊥ = −F`. -/
theorem lemma_4_4 (hPFA : Forcing.ProperForcingAxiom.{u}) {β : Type} [LinearOrder β]
    {C : Type u} [LinearOrder C] (hC : IsCountryman C) {T : Set (Node.{u} β)} (hT : IsATree T) :
    perp T (orientedFamily T C) = orientedFamily T Cᵒᵈ :=
  perp_orientedFamily hPFA embedOfH BasisN.basisN hC hT

/-- **Lemma 4.4** (Moore 2009; PFA), other sign: `(−F)^⊥ = +F`. -/
theorem lemma_4_4' (hPFA : Forcing.ProperForcingAxiom.{u}) {β : Type} [LinearOrder β]
    {C : Type u} [LinearOrder C] (hC : IsCountryman C) {T : Set (Node.{u} β)} (hT : IsATree T) :
    perp T (orientedFamily T Cᵒᵈ) = orientedFamily T C :=
  perp_orientedFamily_orderDual hPFA embedOfH BasisN.basisN hC hT

/-- Proof of **Lemma 4.4** (PFA): the downward closure of a lexicographic copy of `C` in `T` is in
`+F`. -/
theorem downClosure_mem_orientedFamily' (hPFA : Forcing.ProperForcingAxiom.{u}) {β : Type}
    [LinearOrder β] {C : Type u} [LinearOrder C] (hC : IsCountryman C) {T : Set (Node.{u} β)}
    (hT : IsATree T) {y : C → Node.{u} β} (hyT : ∀ c, y c ∈ T)
    (hy : StrictMono fun c ↦ Order.toEndExtensionLex (y c)) :
    {t ∈ T | ∃ c, t ≤ y c} ∈ orientedFamily T C :=
  Universality.downClosure_mem_orientedFamily hPFA embedOfH hC hT hyT hy

/-! ## §5 PFA implies `η_C` is universal

The construction of §5 (closed subtrees `U_ξ`, signs `σ_ξ`, maps `f_ξ`, the sets `Û_ξ`, the
extension of `f_ξ` through `C₀` from Lemma 3.11, the map `Φ : T → η_C` and the proof that `Φ`
preserves order) is formalized in the MR package's `Univ/Universality/` (`SignedCover`, `stage`,
`step`, `phiMap`, `phiMap_strictMono`, `phiMapEmb`, `exists_signedCover`), along a repaired route.
*Replaced* (no Lean statement): the inline claims "every interval of `Û_ξ` disjoint from `U_ξ` is
countable" and "`f_ξ` extends to `Û_ξ`" are replaced by the closure `cl` of unions of the `U_ξ`
and `Ŵ ∈ σF` (`Univ.Universality.hatW_mem_perp`, `cl_mem_perp`, `biUnion_mem_perp`), with a
strict stopping rule. The conclusion is Theorem 1.2 (`theorem_1_2` above). -/

/-! ## §6 Concluding remarks and questions

* The analogy "a linear order without `η` has a nonempty interval embeddable into `ω` or `−ω`":
  as printed it is trivially true (singleton intervals); informal (N/A). -/

/-- **Proposition 6.1** (Moore 2009; PFA), corrected: every Aronszajn line `A` is bi-embeddable with
`η_C`, or contains a nonempty interval bi-embeddable with `C` or with `−C`. As printed, the first
alternative reads "bi-embeddable with `C`", a misprint for `η_C`: `η_C` itself is a counterexample
to the printed form (see the MR package's `MooreDichotomy`). -/
theorem proposition_6_1 (hPFA : Forcing.ProperForcingAxiom.{u}) {C : Type u} [LinearOrder C]
    (hC : IsCountryman C) {A : Type u} [LinearOrder A] (hA : Order.IsAronszajnLine A) :
    Equi A (MooreEta C) ∨
      ∃ I : Set A, I.Nonempty ∧ I.OrdConnected ∧
        (Equi I C ∨ Equi I Cᵒᵈ) :=
  Univ.mooreDichotomy hPFA C A hC hA

/-! * *Definition* (fragmented Aronszajn line, footnote 3): the MR package's `IsFragmented C A`.
* "One can associate a rank to a fragmented Aronszajn line": Moore gives no definition; the MR
  package formalizes Martinez-Ranero's version (`CRank.theorem_4_3`, `CRank.cRank`;
  `Hierarchy.rank`). -/

/-- **Conjecture 6.2** (Moore 2009; PFA), proved by Martinez-Ranero: the Aronszajn lines are well
quasi-ordered by embeddability. -/
theorem conjecture_6_2 (hPFA : Forcing.ProperForcingAxiom.{u}) :
    WellQuasiOrdered
      (fun A B : {L : LinOrd.{u} // Order.IsAronszajnLine L} ↦ Nonempty (A.1 ↪o B.1)) :=
  Papers.martinez_ranero_wqo_aronszajn_lines_2011.theorem_1_2 hPFA

/-! * Suggested route to Conjecture 6.2: "if `Q` is a better quasi-order and `C` is Countryman,
  then `Q^C` is a better quasi-order (PFA)". A proposed lemma, not a claim of the paper; not
  formalized (the conjecture itself is proved above by a different route).
* "The conclusion of Theorem 4.2 implies there are no Kurepa trees": see `Moore2009/NoKurepa.lean`.
* "… hence it has the consistency strength of an inaccessible cardinal", "all conclusions of the
  paper are consistent relative to a Mahlo cardinal" ([KLMV]): metamathematical (N/A).
* Open problems: does the conclusion of Theorem 1.2 have non trivial consistency strength? Does it
  imply `|ℝ| ≤ ℵ₂`? Open questions, not formalized (N/A). -/

end Moore2009
