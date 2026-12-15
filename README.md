# Moore 2009: a universal Aronszajn line, in Lean 4

A Lean 4 / Mathlib formalization of

> J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), no. 1, 121–131,
> [doi:10.4310/MRL.2009.v16.n1.a12](https://doi.org/10.4310/MRL.2009.v16.n1.a12).

The repository contains the `Moore2009` library (directory `Moore2009/`, index
`Moore2009/Paper.lean`), which goes through the paper item by item, and a Palomar layer
(`ChallengeDeps.lean`, `Challenge.lean`, `Bridge.lean`, `Solution.lean`, `NonVacuity.lean`,
`comparator.json`, `formalization.yaml`): Mathlib-only statements of the main results not already
registered elsewhere, checked with comparator. The paper is copyright International Press. Apart
from brief quoted phrases that identify items in the index `Moore2009/Paper.lean` (and in a few
library docstrings), no text of it is reproduced here; results are paraphrased and cited by
number.

The library builds on the Martinez-Ranero package of
[`FarzanAhmedHossain/formal-papers-2011`](https://github.com/FarzanAhmedHossain/formal-papers-2011)
(directory `journals/martinez-ranero-wqo-aronszajn-lines-2011`, revision
`f23518521cb557ac34d77b3c5c403482024f436a`; the "MR package", whose `Univ/` directory already
formalizes much of Moore 2009) and on PaperLib
([`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers) at
`49b5d41e2a5d1ccbb67c171160a8a5edeb37b275`). The modules of both that the library imports are
vendored, verbatim, in `Papers/` and `PaperLib/` (see NOTICE), so that the only dependencies are
Mathlib and TauCeti.

## What is claimed (Palomar entry)

`Challenge.lean` (imports Mathlib only) states eleven theorems, with `sorry` proofs;
`Solution.lean` proves them. All hypotheses are explicit; `PFA` and `MA(ℵ₁)` are stated for forcing
notions in `Type u`, the universe of the linear orders and trees.

| Theorem | Hypothesis | Statement (paraphrase) | Paper item |
|---|---|---|---|
| `countryman_iso_of_embedding_of_MA` | `MA(ℵ₁)` | if `A`, `C` are `ℵ₁`-dense non-stationary Countryman lines and `C` embeds into `A`, then `A ≃o C` | Thm 1.1, isomorphism half, with the embedding as a hypothesis (**weakening**) |
| `countryman_basis_of_MA_clubIso` | `MA(ℵ₁)` + `StdClubIsoHyp` | for Countryman `C`, `D`: `C` or `C*` embeds into `D` | Thm 1.1, basis clause, **corrected** |
| `countryman_iso_or_reverse_of_MA_clubIso` | `MA(ℵ₁)` + `StdClubIsoHyp` | any two `ℵ₁`-dense non-stationary Countryman lines are isomorphic or reverse isomorphic | Thm 1.1, **corrected** |
| `countryman_iso_or_reverse_of_PFA` | `PFA` | the same conclusion | Thm 1.1 with `PFA` in place of `MA(ℵ₁)` (**stronger hypothesis**) |
| `normal_aronszajn_trees_clubIso_of_PFA` | `PFA` | any two normal Aronszajn trees are club isomorphic (`PFA ⇒ StdClubIsoHyp`) | not in the paper (classical; hypothesis of the corrected Thm 1.1) |
| `countryman_lexSquare_iso_of_MA` | `MA(ℵ₁)` | an `ℵ₁`-dense non-stationary Countryman line `C` satisfies `C ×ₗ C ≃o C` | ingredient of the repair of Lemma 3.11, **not the lemma itself** (see below) |
| `non_countryman_contains_countryman_and_reverse` | `PFA` | an Aronszajn line that is not Countryman contains copies of `C` and of `C*`, for every Countryman `C` | Thm 1.3 |
| `aronszajn_has_aleph1Dense_nonStationary` | ZFC | every Aronszajn line has an uncountable `ℵ₁`-dense non-stationary suborder | Fact 2.3 |
| `exists_aleph1Dense_nonStationary_countryman` | ZFC | an `ℵ₁`-dense non-stationary Countryman line exists | supporting statement: the hypotheses of Thm 1.1 are satisfiable |
| `countryman_no_souslin_suborder` | ZFC | a Countryman line has no Souslin suborder | Fact 2.4 |
| `no_kurepa_tree_of_PFA` | `PFA` | there is no Kurepa tree | classical (Baumgartner); proved via the §6 remark (in ZFC, the conclusion of Thm 4.2 excludes Kurepa trees) and Thm 4.2 under `PFA` (**PFA consequence of the remark**, not the remark) |

`StdClubIsoHyp` is the statement "any two normal Aronszajn trees (in `Type u`) are club
isomorphic". Facts 2.3 and 2.4 are lemma-level items of the paper, and the existence statement
is a supporting result: Fact 2.3 shows that every Aronszajn line has suborders of the kind that
Theorem 1.1 is about, and the existence statement shows that its hypotheses are satisfiable by
Countryman lines.

```lean
theorem countryman_iso_of_embedding_of_MA (hMA : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {A C : Type u} [LinearOrder A] [LinearOrder C]
    (hA : IsCountryman A) (hAd : IsAleph1Dense A) (hAns : IsNonStationary A)
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C)
    (hCA : Nonempty (C ↪o A)) : Nonempty (A ≃o C)

theorem countryman_basis_of_MA_clubIso (hMA : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hCI : StdClubIsoHyp.{u}) {C D : Type u} [LinearOrder C] [LinearOrder D]
    (hC : IsCountryman C) (hD : IsCountryman D) :
    Nonempty (C ↪o D) ∨ Nonempty (Cᵒᵈ ↪o D)

theorem countryman_iso_or_reverse_of_MA_clubIso
    (hMA : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) (hCI : StdClubIsoHyp.{u})
    {A C : Type u} [LinearOrder A] [LinearOrder C]
    (hA : IsCountryman A) (hAd : IsAleph1Dense A) (hAns : IsNonStationary A)
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C) :
    Nonempty (A ≃o C) ∨ Nonempty (A ≃o Cᵒᵈ)

theorem countryman_iso_or_reverse_of_PFA (hPFA : ProperForcingAxiom.{u})
    {A C : Type u} [LinearOrder A] [LinearOrder C]
    (hA : IsCountryman A) (hAd : IsAleph1Dense A) (hAns : IsNonStationary A)
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C) :
    Nonempty (A ≃o C) ∨ Nonempty (A ≃o Cᵒᵈ)

theorem normal_aronszajn_trees_clubIso_of_PFA (hPFA : ProperForcingAxiom.{u})
    (T T' : Type u) [PartialOrder T] [PartialOrder T'] (hT : IsAronszajnTree T)
    (hTn : IsNormalTree T) (hT' : IsAronszajnTree T') (hT'n : IsNormalTree T') :
    ClubIsomorphic T T'

theorem countryman_lexSquare_iso_of_MA (hMA : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {C : Type u} [LinearOrder C] (hC : IsCountryman C) (hCd : IsAleph1Dense C)
    (hCns : IsNonStationary C) : Nonempty (C ×ₗ C ≃o C)

theorem non_countryman_contains_countryman_and_reverse (hPFA : ProperForcingAxiom.{u})
    {A : Type u} [LinearOrder A] (hA : IsAronszajnLine A) (hnot : ¬ IsCountryman A)
    {C : Type u} [LinearOrder C] (hC : IsCountryman C) :
    Nonempty (C ↪o A) ∧ Nonempty (Cᵒᵈ ↪o A)

theorem aronszajn_has_aleph1Dense_nonStationary {A : Type u} [LinearOrder A]
    (hA : IsAronszajnLine A) :
    ∃ S : Set A, ¬ S.Countable ∧ IsAleph1Dense S ∧ IsNonStationary S

theorem exists_aleph1Dense_nonStationary_countryman :
    ∃ (C : Type u) (_ : LinearOrder C), IsCountryman C ∧ IsAleph1Dense C ∧ IsNonStationary C

theorem countryman_no_souslin_suborder {C : Type u} [LinearOrder C] (hC : IsCountryman C) :
    ¬ HasSouslinSuborder C

theorem no_kurepa_tree_of_PFA (hPFA : ProperForcingAxiom.{u}) (T : Type u) [PartialOrder T] :
    ¬ IsKurepaTree T
```

(The names `MartinsAxiom`, `ProperForcingAxiom`, `IsAronszajnLine`, `IsCountryman`,
`IsAleph1Dense`, `IsNonStationary`, `StdClubIsoHyp`, `IsAronszajnTree`, `IsNormalTree`,
`ClubIsomorphic`, `HasSouslinSuborder`, `IsKurepaTree` are those of namespace
`UniversalAronszajn`, opened in both files.)

### Statements that differ from the printed ones

Six of the eleven theorems are not the printed statements (see "Errata" below for details). Of
the other five, Theorem 1.3, Fact 2.3 and Fact 2.4 are as printed (Theorem 1.3 in its "every
Countryman line" form), `exists_aleph1Dense_nonStationary_countryman` is a supporting statement,
and `normal_aronszajn_trees_clubIso_of_PFA` is not a result of the paper.

* **Theorem 1.1** is printed with the hypothesis `MA(ℵ₁)` alone. As printed it is consistently
  false, so not provable from `MA(ℵ₁)`: its proof sketch needs one line to embed into the other or into its reverse, which is the basis
  clause, and that clause consistently fails under `MA(ℵ₁)` (J. T. Moore and S. Todorčević,
  arXiv:2610.05574, Theorem 4.3(2) and Remark 4.4; L. Polymeris, arXiv:2610.05582, Theorem A).
  `countryman_basis_of_MA_clubIso` and `countryman_iso_or_reverse_of_MA_clubIso` add the
  hypothesis `StdClubIsoHyp`, as proposed by Polymeris (footnote 2) and by J. Krueger and
  E. Martinez Mendoza (arXiv:2607.23757, footnote 4). These are two corrected forms. The library
  also proves Theorem 1.1 from a weaker sufficient hypothesis, (2′) of Krueger–Martinez Mendoza
  (`Moore2009.theorem_1_1_stdClubIso2`), which is not stated in the Challenge.
* Two further statements of Theorem 1.1 change its hypotheses: the isomorphism half
  (`countryman_iso_of_embedding_of_MA`) needs only `MA(ℵ₁)` but assumes that `C` embeds into `A`
  (a weakening), and `countryman_iso_or_reverse_of_PFA` replaces `MA(ℵ₁)` by the stronger `PFA`.
* **Lemma 3.11** (`MA(ℵ₁)`) is stated in the paper for every Countryman line `C` and asserts a
  suborder `C₀ ⊆ C` with copies of `ℚ` around the points outside it. As printed it is satisfied
  trivially (take `C₀ = C`); its proof gives only an embedding of `C ×ₗ ℚ` into `C`, and
  `C ×ₗ ℚ ≃o C` is false for `ℵ₁`-dense `C`. `countryman_lexSquare_iso_of_MA`
  (`C ×ₗ C ≃o C`, with the added hypotheses that `C` is `ℵ₁`-dense and non-stationary) is the
  ingredient of the library's repair, and follows directly from the isomorphism half of
  Theorem 1.1. It is not Lemma 3.11. The library proves Lemma 3.11 only partially: in the
  "roomy copy" reading of its conclusion (`Moore2009.lemma_3_11`, an interpretation of what §5
  uses), for `ℵ₁`-dense non-stationary `C`; the case of a general Countryman line is not
  formalized (see the index row for Lemma 3.11).
* **No Kurepa trees** (`no_kurepa_tree_of_PFA`) is the `PFA` consequence of a ZFC remark in §6
  (the conclusion of Theorem 4.2 excludes Kurepa trees), not the remark itself.

### Relation to the companion entry

Moore's Theorem 1.2 (universality of `η_C`) and Proposition 6.1 (the dichotomy, corrected), the
two-element basis under `PFA`, the minimality of Countryman lines under `MA(ℵ₁)` and the existence
of Countryman lines are registered with the companion entry
[`FarzanAhmedHossain/aronszajn-lines-lean`](https://github.com/FarzanAhmedHossain/aronszajn-lines-lean)
at `ba9fb70d4daa5e64defa58a0bd4733e9254a7e3d` ("Aronszajn lines under PFA"). None of them is
restated here, and none of the eleven theorems above is stated there. The two entries share the
vendored PaperLib and MR modules and the Mathlib-only copies of the forcing, `MA`, `PFA`,
Aronszajn-line and Countryman-line definitions (sections 1-5 of `ChallengeDeps.lean`).

## The definition layer (`ChallengeDeps.lean`)

`ChallengeDeps.lean` imports only Mathlib and defines, in namespace `UniversalAronszajn`, a copy of
every PaperLib, MR-package or `Moore2009` definition that the statements need. `Challenge.lean`
contains that text verbatim (after its own header), so its only import is Mathlib;
`Solution.lean` imports `ChallengeDeps`, so the constants the two files name are the same. Each
copy has the body of its source; only the namespace differs. Mathlib's `Order.PFilter`,
`IsCofinal`, `IsLowerSet`, `IsClub` (clubs in `ω₁`), `Cardinal.aleph`, `Ordinal.omega`, `Lex`,
`Preorder.topology`, `OrderTopology`, `TopologicalSpace.SeparableSpace` are used directly.

| `UniversalAronszajn.` | mirrors | file |
|---|---|---|
| `Compat`, `IsDense`, `IsGenericFilter` | `Forcing.Compat`, `Forcing.IsDense`, `Order.PFilter.IsGeneric` | PaperLib/SetTheory/Forcing/Basic.lean |
| `IsPredenseBelow`, `IsMasterFor`, `IsMasterCondition`, `IsProper` | `Forcing.*` (same names) | PaperLib/SetTheory/IteratedProperForcing/ProperPoset.lean |
| `CountableSubset` (+ `instSetLike`, `instPartialOrder`, `omegaSup`, `IsOmegaChainClosed`, `IsClub`) | `Set.CountableSubset` (same names) | PaperLib/SetTheory/IteratedProperForcing/CountableClub.lean |
| `ProperForcingAxiomAt`, `ProperForcingAxiom` | `Forcing.*` (same names) | PaperLib/SetTheory/IteratedProperForcing/ProperForcingAxiom.lean |
| `Compatible`, `Incompatible`, `IsForcingAntichain`, `IsDenseSet`, `HasCountableChainCondition`, `MartinsAxiom` | `Order.*`, `Cardinal.MartinsAxiom` | PaperLib/SetTheory/BanachBiorthogonalConsistency/MartinsAxiom.lean |
| `IsAronszajnLine` | `Order.IsAronszajnLine` | PaperLib/Topology/Order/SuslinLine/Defs.lean |
| `IsCountryman` | `Papers.martinez_ranero_wqo_aronszajn_lines_2011.IsCountryman` | MR package, Countryman.lean |
| `Omega1` | `Papers.….Omega1` | MR package, SumTools.lean |
| `IsAleph1Dense`, `IsNonStationary` | `Papers.….Univ.IsAleph1Dense`, `Papers.….Univ.IsNonStationary` | MR package, Univ/DefsLine.lean |
| `IsSetTheoreticTree`, `treeHeight`, `IsTreeChain` | `Order.*` (same names) | PaperLib/SetTheory/IteratedProperForcing/MartinsAxiomConsequences.lean |
| `treeLevel`, `IsKappaTree`, `IsOmega1Tree` | `Order.*` (same names) | PaperLib/SetTheory/Cardinal/EndExtensionTree.lean |
| `ofΩ` | `Moore2009.Kurepa.OmegaOneTree.ofΩ` | Moore2009/Kurepa/Normalize.lean |
| `restrictHeights`, `IsAronszajnTree`, `IsNormalTree`, `ClubIsomorphic`, `StdClubIsoHyp` | `Moore2009.*` (same names) | Moore2009/ClubIso/Abstract.lean |
| `IsCofinalBranchOmega1`, `IsKurepaTree` | `Moore2009.*` (same names) | Moore2009/NoKurepa.lean |
| `IsCellularFamily`, `cellularity` | `TopologicalSpace.*` (same names) | PaperLib/Topology/Metrizable/CardinalInvariants.lean |
| `HasSuslinProperty` | `TopologicalSpace.HasSuslinProperty` | PaperLib/Topology/Cardinal/Defs.lean |
| `IsSuslinLine` | `TopologicalSpace.IsSuslinLine` | PaperLib/Topology/Order/SuslinLine/Defs.lean |
| `HasSouslinSuborder` | `Moore2009.HasSouslinSuborder` | Moore2009/NoSouslin.lean |

`Bridge.lean` (untrusted) proves the translations: `IsProper`, `ProperForcingAxiomAt` and
`MartinsAxiom` agree with PaperLib's in both directions (clubs of the two copies of `[X]^{≤ω}`
correspond under the evident bijection); `IsNormalTree` agrees field by field, and hence
`StdClubIsoHyp`; every other copy is definitionally equal to its source (`Iff.rfl` / `rfl`). So
the copies agree with their sources definitionally, or, for the forcing axioms, properness and
normality, by proved equivalences.

## Non-vacuity (`NonVacuity.lean`)

`NonVacuity.lean` (untrusted, not part of the comparator check) shows, for the definitions of
`ChallengeDeps.lean`:

* `exists_normal_aronszajn_tree`: normal Aronszajn trees exist, so `StdClubIsoHyp` quantifies over
  a nonempty class;
* `exists_aronszajn_not_countryman`: `C + C*` is an Aronszajn line that is not Countryman (for a
  Countryman line `C`), so Theorem 1.3 is not vacuous;
* `properForcingAxiomAt_calibration`, `martinsAxiom_calibration`: `PFA(ℵ₀)` and `MA(ℵ₀)` hold,
  `PFA(ℵ₂)`, `PFA(𝔠)` and `MA(𝔠)` are refutable, so `ℵ₁` is the only nontrivial value;
* `exists_omega1Tree_countable_levels`, `hasSuslinProperty_univ_real`,
  `not_separableSpace_univ_lex_real_int`: partial checks on the predicates negated by
  `no_kurepa_tree_of_PFA` and `countryman_no_souslin_suborder`. The `ω₁`-tree and
  countable-levels clauses of `IsKurepaTree` hold together (for any Aronszajn tree), and each of
  the two topological clauses of `HasSouslinSuborder` holds for some suborder with its own order
  topology (ccc: `Set.univ ⊆ ℝ`; not separable: `Set.univ ⊆ ℝ ×ₗ ℤ`). Whether the predicates
  themselves are satisfiable is independent of ZFC, so it cannot be checked.

That the line hypotheses of Theorem 1.1 are satisfiable is the Challenge theorem
`exists_aleph1Dense_nonStationary_countryman`. The consistency of `PFA`, and hence of
`StdClubIsoHyp`, cannot be proved in Lean.

## How the theorems are proved

`Solution.lean` restates the Challenge theorems and proves each by a short delegation through the
bridges of `Bridge.lean`:

* Theorem 1.1, isomorphism half: `Moore2009.theorem_1_1_of_orderEmbedding` (`Thm11.lean`):
  Moore's argument (Lemmas 3.3, 3.4, 3.6 and 3.10, for the copy of `C` inside `A`) and one
  application of `MA(ℵ₁)`, whose generic filter yields an isomorphism `A → C`.
* Corrected Theorem 1.1 and basis clause: `Moore2009.clubIsoHyp_of_std` (`ClubIso/Std.lean`) turns
  `StdClubIsoHyp` for abstract trees into club isomorphism of the trees of sequences used in the
  library; `theorem_1_1_basis_clubIso` (`ClubIso/Main.lean`) derives the orientation of two
  Countryman lines from `MA(ℵ₁)` and that hypothesis, and `theorem_1_1_stdClubIso`
  (`ClubIso/WeakStd.lean`) combines it with the isomorphism half.
* Under `PFA`: `theorem_1_1_of_pfa` (`Thm11.lean`); `stdClubIsoHyp_of_pfa` (`ClubIso/StdPFA.lean`)
  codes abstract normal trees as trees of sequences and applies the club-isomorphism theorem under
  `PFA` of the MR package.
* Repair ingredient of Lemma 3.11: `lemma_3_11_iso` (`Lemma311.lean`), from the isomorphism half
  of Theorem 1.1, since `C ×ₗ C` is again `ℵ₁`-dense, non-stationary and Countryman.
* Theorem 1.3: `Moore2009.theorem_1_3` (`Thm13.lean`), derived from the dichotomy of the MR package
  (Proposition 6.1, corrected), not by Moore's argument.
* Fact 2.3: the MR package's `Univ.exists_aleph1Dense_nonStationary`; the existence statement
  combines it with the MR package's `exists_isCountryman` (Countryman lines exist; Todorčević's
  construction) and the fact that uncountable suborders of Countryman lines are Countryman.
* Fact 2.4: `Moore2009.fact_2_4` (`NoSouslin.lean`), a ZFC proof (the MR package had it only under
  `MA(ℵ₁)`).
* No Kurepa trees: `Moore2009.not_isKurepaTree` (`NoKurepa.lean`, Moore's §6 remark that the
  conclusion of Theorem 4.2 excludes Kurepa trees) applied to the MR package's `Univ.phiPFA`
  (Theorem 4.2 under `PFA`).

## Building and checking

Lean `v4.36.0`; Mathlib and TauCeti at the revisions pinned in `lakefile.toml` and
`lake-manifest.json`.

```sh
lake exe cache get   # Mathlib cache
lake build           # PaperLib, Papers, Moore2009 and the Palomar files
```

`Challenge.lean` warns "declaration uses 'sorry'" by design; the vendored libraries and
`Moore2009` are built with the options they were developed under (warnings are errors). The first
build compiles the vendored PaperLib and MR modules and the library.

`comparator.json` lists the eleven theorems and permits only `propext`, `Quot.sound`,
`Classical.choice`. With Lean ≥ v4.35.0 the comparator is built into Lake (it needs
`bubblewrap`):

```sh
lake comparator      # reads comparator.json
```

Alternatively use [`leanprover/comparator`](https://github.com/leanprover/comparator) as described
in its README. To check a single file, run `lake env lean <File>.lean`.

## The `Moore2009` library

`Moore2009/Paper.lean` is the index. It goes through the paper in order, and for each item it
does one of three things:

- restates the item, with a one-line proof from the MR package;
- points to the file of `Moore2009/` where the item is stated and proved;
- explains why the item is replaced (arguments in generic extensions) or not applicable
  (metamathematical remarks, open questions).

### Status of the library

Everything imported by `Moore2009/Paper.lean` (the default target `Moore2009`) is free of
`sorry`, and every theorem in it depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`. There are no `sorry`s anywhere in the repository. Theorem 1.1 is proved in corrected
form: from `MA_ℵ1` plus club isomorphism of normal Aronszajn trees (`ClubIsoHyp`,
`theorem_1_1_clubIso`), and unconditionally under PFA. As printed (from `MA_ℵ1` alone) it is
consistently false; see the errata. The textbook statement for abstract trees implies
`ClubIsoHyp` (`clubIsoHyp_of_std`, `ClubIso/Std.lean`), and Theorem 1.1 is also proved from
`MA_ℵ1` plus the weaker (2′) of Krueger–Martinez Mendoza (`ClubIsoHyp2`,
`theorem_1_1_clubIso2`, `ClubIso/Weak.lean`; a strengthening made here, not found in the cited
literature).

Proofs follow Moore 2009 unless noted in the table or in the files' docstrings. Many items reuse
the MR package's proofs.

### Item → Lean map

Paths without a directory are in the MR package. "Paper" means a restatement in
`Moore2009/Paper.lean`. Statuses: **proved**; **proved-corrected** (the printed statement or
proof is wrong; the corrected form is proved); **replaced** (explained); **N/A**
(metamathematical or informal); **partial**; **open**.

| Paper item | Hyp. | Lean | Status |
|---|---|---|---|
| Abstract: η_C as a direct limit | ZFC | `Bookkeeping.lean`: `etaLevel`, `etaLevel_mono`, `iUnion_etaLevel`, `exists_etaLevel_orderIso` | proved (reformulated: levels ζ_C^N, not products of ±C) |
| §1: Aronszajn line, Countryman line (defs) | — | `Order.IsAronszajnLine`, `IsCountryman` | proved (defs) |
| §1: PFA ⇒ MA_ℵ1 | — | Paper `martinsAxiom_of_pfa` | proved |
| §1: two-element basis [10] | PFA | Paper `two_element_basis` | proved |
| §1: Countryman lines exist; Countryman ⇒ Aronszajn | ZFC | Paper `exists_countryman`, `isAronszajnLine_of_isCountryman` | proved |
| §1: no uncountable order embeds into C and −C | ZFC | Paper `countable_of_embeds_both` | proved |
| §1: no one-element basis | ZFC | `Bookkeeping.lean`: `not_exists_one_element_basis` | proved |
| Theorem 1.1: isomorphism given C ↪ A | MA_ℵ1 | `Thm11.lean`: `theorem_1_1_of_orderEmbedding` | proved |
| Theorem 1.1: full statement and basis clause | MA_ℵ1 | `ClubIso/Main.lean`: `theorem_1_1_clubIso`, `theorem_1_1_basis_clubIso`, `countrymanOrientation_of_ma_clubIso` (hypothesis `ClubIsoHyp`), `clubIsoHyp_of_pfa`, `clubIsoHyp_iff`; `ClubIso/Std.lean`: `clubIsoHyp_of_std` (textbook hypothesis `StdClubIsoHyp` implies `ClubIsoHyp`); `ClubIso/StdPFA.lean`: `stdClubIsoHyp_of_pfa` (PFA implies `StdClubIsoHyp`; also `stdClubIsoHypKMM_of_pfa`, `stdClubIsoHypInf_of_pfa`, `stdClubIsoHyp2_of_pfa`, `stdClubIsoHyp2KMM_of_pfa`, `stdClubIsoHyp2Inf_of_pfa`); `ClubIso/Weak.lean`, `WeakStd.lean`: `theorem_1_1_clubIso2`, `theorem_1_1_basis_clubIso2` (weaker hypothesis (2′), `ClubIsoHyp2`), `clubIsoHyp2_of_std2Inf`; `Thm11.lean`: `theorem_1_1`, `theorem_1_1_basis` (hypothesis `CountrymanOrientation`), `theorem_1_1_of_pfa`, `countrymanOrientation_of_pfa` | **proved-corrected** (erratum): from MA_ℵ1 + club isomorphism of normal Aronszajn trees (the corrected hypothesis of Polymeris 2026 and Krueger–Martinez Mendoza 2026, after the refutation by Moore–Todorčević 2026 / Polymeris 2026), and under PFA; false as printed (consistently, under MA_ℵ1) |
| ζ_C, η_C (defs) | — | `MooreZeta`, `MooreEta` | proved (defs) |
| Theorem 1.2 | PFA | Paper `theorem_1_2` | proved |
| η_C is Aronszajn | ZFC | Paper `isAronszajnLine_mooreEta` | proved |
| Theorem 1.3 (and its "every Countryman line" form) | PFA | `Thm13.lean`: `theorem_1_3`, `theorem_1_3_some`, `theorem_1_3_iff` | proved |
| §2: \|A\| = ℵ1; a_α order preserving | ZFC | Paper `mk_eq_aleph_one`, `firstDiffLt_charSeq` | proved |
| §2: points have countable cofinality/coinitiality | ZFC | `EmbedOfH.exists_countable_cofinal'`, `exists_countable_coinitial'` | proved |
| Fact 2.1 | ZFC | Paper `fact_2_1` | proved |
| Fact 2.2 | ZFC | Paper `fact_2_2` | proved-corrected (bound `min(E ∖ (min(α,β)+1))`) |
| T_A | ZFC | Paper `exists_lineTree'` | proved |
| ℵ1-dense, non stationary (defs) | — | `IsAleph1Dense`, `IsNonStationary` | proved (defs) |
| Fact 2.3 | ZFC | Paper `fact_2_3` | proved |
| Fact 2.4 and its "equivalently" | ZFC | `NoSouslin.lean`: `fact_2_4`, `fact_2_4_tree`, `fact_2_4_iff` | proved |
| (H); "(H) ⇒ no Souslin suborder" | ZFC | `Defs.lean`: `HypH`; `NoSouslin.lean`: `not_hasSouslinSuborder_of_hypH` | proved |
| Definitions 3.1, 3.2 (and footnote 2) | — | `OrderCond`, `Respects`, `RespCond` | proved (defs) |
| Q0 is not c.c.c. | ZFC | `Q0.lean`: `not_ccc_Q0` | proved |
| Lemma 3.3 | ZFC | Paper `lemma_3_3` | proved |
| Standard form | (H) | `Lemma34.lean`: `IsStandardForm`, `exists_isStandardForm` | proved-corrected (needs the sequence to respect a club) |
| Lemma 3.4 | (H) | `Lemma34.lean`: `lemma_3_4` | proved |
| C^{2n} is a countable union of chains | ZFC | `CountrymanPowers.lean`: `isCountableChainUnion_pi`, `isCountableChainUnion_pi_prod` | proved |
| Definition 3.5; elementary ordinals; Q is c.c.c. | (H) | `Lemma34.lean`: `IsFastEnough`, `IsElementaryOrdinal`, `exists_club_isElementaryOrdinal`, `hasCCC_of_isFastEnough` | proved ("disjoint" read as disjoint supports) |
| Lemma 3.6 | ZFC | `Lemma34.lean`: `lemma_3_6` | proved |
| Club E_q fast enough for a sequence | (H) | `Lemma34.lean`: `exists_club_isFastEnoughFor` | proved |
| Claim: for Countryman A, C, MA_ℵ1 and Lemma 3.10 give Thm 1.1 | MA_ℵ1 | `Thm11.lean` | proved-corrected (see Theorem 1.1) |
| Remark: Baumgartner's club forcing gives fast clubs | — | — | N/A (alternative method, not formalized) |
| Lemma 3.7, Remark 3.8, Δ-equivalence, Claim 3.9 | V[G] | Paper `embed_of_hypH` (`Univ.embedOfH`) | replaced (generic extensions are not expressible; one PFA application with side conditions instead) |
| Lemma 3.10 | ZFC | `Lemma310.lean`: `lemma_3_10_dom`, `lemma_3_10_range`, `lemma_3_10` | proved (ZFC form: every club below some E0) |
| Lemma 3.11 | MA_ℵ1 | `Lemma311.lean`: `lemma_3_11_printed`, `lemma_3_11_embedding`, `not_nonempty_lexProd_rat_orderIso`, `lemma_3_11_iso`, `lemma_3_11`, `lemma_3_11_suborder` | **partial**, proved-corrected: printed form trivial; proof's C×ℚ step corrected to C×C; roomy form proved for ℵ1-dense non stationary C, and relativized to a suborder for general C; general C not formalized |
| Remark 3.12 | ZFC | `Lemma311.lean`: `remark_3_12` | proved (existential reading: for some Countryman C) |
| §4: subtree; Definition 4.1 and remarks | ZFC | `IsSubtree`, `perp`; `Bookkeeping.lean`: `IsPredense`, `isSubtree_inter`, `isPredense_union_perp`, `subset_perp_perp` | proved |
| ±F ⊆ ∓F^⊥ | ZFC | Paper `orientedFamily_orderDual_subset_perp'`, `orientedFamily_subset_perp_orderDual'` | proved |
| Theorems 4.2, 4.3; Lemma 4.4 | PFA | Paper `theorem_4_2`, `theorem_4_3`, `lemma_4_4`, `lemma_4_4'`, `downClosure_mem_orientedFamily'` | proved (trees of sequences T ⊆ β^{<ω1}) |
| §5: Φ : T → η_C | PFA | `Univ/Universality/` | proved, along a repaired route |
| §5 inline claims on Û_ξ | PFA | — | replaced (by the `cl`/`Ŵ` route; see Paper §5) |
| Proposition 6.1 | PFA | Paper `proposition_6_1` | proved-corrected (misprint C ↦ η_C) |
| Fragmented lines; rank | PFA | `IsFragmented`; `CRank.theorem_4_3` | proved (Martinez-Ranero's version of the rank; Moore gives no definition) |
| Conjecture 6.2 | PFA | Paper `conjecture_6_2` | proved (Martinez-Ranero) |
| Q^C bqo route to Conjecture 6.2 | PFA | — | N/A (proposed lemma, not a claim) |
| Conclusion of Thm 4.2 ⇒ no Kurepa trees | ZFC | `NoKurepa.lean`: `not_isKurepaNodeTree`, `not_isKurepaTree` | proved |
| Remarks on PFA, Woodin's model, footnote 1, [21] citation, analogies | — | documented in Paper | N/A |
| Consistency-strength remarks; open questions | — | documented in Paper | N/A |

### Errata found

- **Fact 2.2**: the bound `Δ_A(α, β) < min(E ∖ α)` fails when `α ∈ E`; the correct bound (the
  one used for `T_A`) is `min(E ∖ (min(α, β) + 1))`.
- **Theorem 1.1, orientation gap**: the sketch applies Lemma 3.6, which needs `C` to embed into
  `A`; nothing in the paper supplies this (for `A ≅ −C` the poset need not be c.c.c.). The gap is
  exactly the `MA_ℵ1` basis clause (`isCountryman_sumLex_or_sumLex_orderDual_iff`). That
  clause (claimed in Todorčević's *Walks on ordinals*, 2.1.13) does not follow from `MA_ℵ1`: it is
  consistent with `MA_ℵ1` that there are `2^ℵ1` pairwise far Countryman lines (J. T. Moore and
  S. Todorčević, arXiv:2610.05574, Theorem 4.3(2) and Remark 4.4; L. Polymeris, arXiv:2610.05582,
  Theorem A). So Theorem 1.1 as printed is not provable from `MA_ℵ1`. It is proved here under
  `MA_ℵ1` plus "any two normal Aronszajn trees are club isomorphic" (the hypothesis named by
  Polymeris, footnote 2, and by J. Krueger and E. Martinez Mendoza, arXiv:2607.23757,
  footnote 4), formalized as `ClubIsoHyp` in `Moore2009/ClubIso/Main.lean`:
  `countrymanOrientation_of_ma_clubIso`, `theorem_1_1_basis_clubIso`, `theorem_1_1_clubIso`.
  PFA implies `ClubIsoHyp` (`clubIsoHyp_of_pfa`). Fidelity: `ClubIso/Abstract.lean` defines
  normal Aronszajn trees and club isomorphism for abstract trees (`StdClubIsoHyp`), and
  `ClubIso/Std.lean` proves `clubIsoHyp_of_std : StdClubIsoHyp → ClubIsoHyp`. Weaker hypothesis:
  `ClubIso/Weak.lean`, `ClubIso/WeakStd.lean` prove Theorem 1.1 from `MA_ℵ1` and (2′) "any two
  normal Aronszajn trees contain normal downwards closed subtrees which are club isomorphic"
  (Krueger–Martinez Mendoza, introduction): `ClubIsoHyp2`, `theorem_1_1_clubIso2`,
  `clubIsoHyp2_of_std2Inf`, `theorem_1_1_stdClubIso2` (`StdClubIsoHyp2KMM` is (2′) verbatim;
  `StdClubIsoHyp2`, `StdClubIsoHyp2Inf` are the variants for the other normality conventions).
  Using (2′) for Theorem 1.1 is a strengthening made in this formalization (not found in the
  cited literature). PFA implies
  `ClubIsoHyp` and `ClubIsoHyp2` (`clubIsoHyp_of_pfa`, `clubIsoHyp2_of_pfa`) and all the abstract
  forms (`ClubIso/StdPFA.lean`: `stdClubIsoHyp_of_pfa`, `stdClubIsoHypKMM_of_pfa`,
  `stdClubIsoHypInf_of_pfa`, `stdClubIsoHyp2_of_pfa`, `stdClubIsoHyp2KMM_of_pfa`,
  `stdClubIsoHyp2Inf_of_pfa`), by coding abstract trees as trees of sequences and applying
  Martinez-Ranero's club isomorphism theorem under PFA.
- **Standard form** (proof of Lemma 3.4): false for arbitrary uncountable sequences of disjoint
  conditions; true for sequences respecting a club, which is how it is used.
- **Lemma 3.11**: the printed conclusion is trivially satisfied by `C0 = C`; the proof only
  produces `C ×ₗ ℚ ↪o C` (surjectivity gap), and `C ×ₗ ℚ ≃o C` is false for `ℵ1`-dense `C`.
  The repair uses `C ×ₗ C ≃o C`.
- **Proposition 6.1**: "bi-embeddable with `C`" in the first alternative is a misprint for
  `η_C` (`η_C` itself is a counterexample to the printed form).

### Conventions of the library

The bridges to the MR package and PaperLib are listed at the top of `Moore2009/Paper.lean`.
These cover what "Aronszajn line" and "Countryman line" mean, how PFA and MA_ℵ1 are formalized,
how lines are enumerated by ω1, and the restriction of §4 to trees of sequences.

## Licence, vendored code and authorship

The code is released under the Apache License 2.0 (`LICENSE`). `PaperLib/` and `Papers/` are
verbatim copies of Apache-2.0 code; see `NOTICE`. Author and maintainer: Farzan Ahmed Hossain.
How the code was produced is recorded under `automation` in `formalization.yaml`.
