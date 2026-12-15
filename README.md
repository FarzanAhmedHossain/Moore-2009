# Moore 2009: a universal Aronszajn line, in Lean 4

A Lean 4 formalization of

> J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), no. 1, 121–131.

It covers every definition, fact, lemma, theorem, claim and mathematical remark of the paper.
Most of the paper was already formalized in the Martinez-Ranero package
(`Papers.martinez_ranero_wqo_aronszajn_lines_2011`, directory `Univ/`, the "MR package"). This
project reuses those proofs and adds the items the package does not state.

`Moore2009/Paper.lean` is the index. It goes through the paper in order, and for each item it
does one of three things:

- restates the item, with a one-line proof from the MR package;
- points to the file of `Moore2009/` where the item is stated and proved;
- explains why the item is replaced (arguments in generic extensions) or not applicable
  (metamathematical remarks, open questions).

## Status

Everything imported by `Moore2009/Paper.lean` (the default target `Moore2009`) is free of
`sorry`, and every theorem in it depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`. There are no `sorry`s anywhere in the repository. Theorem 1.1 is proved in corrected
form: from `MA_ℵ1` plus club isomorphism of normal Aronszajn trees (`ClubIsoHyp`,
`theorem_1_1_clubIso`), and unconditionally under PFA. As printed (from `MA_ℵ1` alone) it is
consistently false; see the errata. The textbook statement for abstract trees implies
`ClubIsoHyp` (`clubIsoHyp_of_std`, `ClubIso/Std.lean`), and Theorem 1.1 is also proved from
`MA_ℵ1` plus the weaker (2′) of Krueger–Martinez Mendoza (`ClubIsoHyp2`,
`theorem_1_1_clubIso2`, `ClubIso/Weak.lean`; a strengthening made here, not in the literature).

Proofs follow Moore 2009 unless noted in the table or in the files' docstrings. Many items reuse
the MR package's proofs.

## Item → Lean map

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
| Theorem 1.3 (and "equivalently any") | PFA | `Thm13.lean`: `theorem_1_3`, `theorem_1_3_some`, `theorem_1_3_iff` | proved |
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
| "Q0 fails the c.c.c." | ZFC | `Q0.lean`: `not_ccc_Q0` | proved |
| Lemma 3.3 | ZFC | Paper `lemma_3_3` | proved |
| Standard form | (H) | `Lemma34.lean`: `IsStandardForm`, `exists_isStandardForm` | proved-corrected (needs the sequence to respect a club) |
| Lemma 3.4 | (H) | `Lemma34.lean`: `lemma_3_4` | proved |
| C^{2n} is a countable union of chains | ZFC | `CountrymanPowers.lean`: `isCountableChainUnion_pi`, `isCountableChainUnion_pi_prod` | proved |
| Definition 3.5; elementary ordinals; Q is c.c.c. | (H) | `Lemma34.lean`: `IsFastEnough`, `IsElementaryOrdinal`, `exists_club_isElementaryOrdinal`, `hasCCC_of_isFastEnough` | proved ("disjoint" read as disjoint supports) |
| Lemma 3.6 | ZFC | `Lemma34.lean`: `lemma_3_6` | proved |
| Club E_q fast enough for a sequence | (H) | `Lemma34.lean`: `exists_club_isFastEnoughFor` | proved |
| "A, C Countryman: MA_ℵ1 + Lemma 3.10 give Thm 1.1" | MA_ℵ1 | `Thm11.lean` | proved-corrected (see Theorem 1.1) |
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

## Errata found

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
  Using (2′) for Theorem 1.1 is a strengthening made in this formalization. PFA implies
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

## Building

This needs the toolchain in `lean-toolchain` (Lean v4.36.0) and the two dependencies pinned in
`lakefile.toml`: PaperLib, and the MR package from its subdirectory
`journals/martinez-ranero-wqo-aronszajn-lines-2011`.

```sh
lake exe cache get   # Mathlib cache, if available
lake build Moore2009          # the verified library (warnings are errors)
```

To check a single file, run `lake env lean Moore2009/<File>.lean`.

## Conventions

The bridges to the MR package and PaperLib are listed at the top of `Moore2009/Paper.lean`.
These cover what "Aronszajn line" and "Countryman line" mean, how PFA and MA_ℵ1 are formalized,
how lines are enumerated by ω1, and the restriction of §4 to trees of sequences.
