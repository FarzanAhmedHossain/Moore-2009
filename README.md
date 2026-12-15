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

This is a skeleton. Every statement is in place, and the item files still contain `sorry`
placeholders (see the table).

## Item → Lean map

Paths without a directory are in the MR package. "Paper" means a restatement in
`Moore2009/Paper.lean`.

| Paper item | Hyp. | Lean | Status |
|---|---|---|---|
| Abstract: η_C as a direct limit | ZFC | `Bookkeeping.lean`: `etaLevel`, `iUnion_etaLevel`, `exists_etaLevel_orderIso` | iso open |
| §1: Aronszajn line, Countryman line (defs) | — | `Order.IsAronszajnLine`, `IsCountryman` | done |
| §1: PFA ⇒ MA_ℵ1 | — | Paper `martinsAxiom_of_pfa` | done |
| §1: two-element basis [10] | PFA | Paper `two_element_basis` | done |
| §1: Countryman lines exist; Countryman ⇒ Aronszajn | ZFC | Paper `exists_countryman`, `isAronszajnLine_of_isCountryman` | done |
| §1: no uncountable order embeds into C and −C | ZFC | Paper `countable_of_embeds_both` | done |
| §1: no one-element basis | ZFC | `Bookkeeping.lean`: `not_exists_one_element_basis` | done |
| Theorem 1.1 | MA_ℵ1 | `Thm11.lean`: `theorem_1_1`, `theorem_1_1_of_orderEmbedding`, `theorem_1_1_basis`, `isCountryman_sumLex_or_sumLex_orderDual` | basis proved from orientation lemma; rest open |
| ζ_C, η_C (defs) | — | `MooreZeta`, `MooreEta` | done |
| Theorem 1.2 | PFA | Paper `theorem_1_2` | done |
| η_C is Aronszajn | ZFC | Paper `isAronszajnLine_mooreEta` | done |
| Theorem 1.3 | PFA | `Thm13.lean`: `theorem_1_3`, `theorem_1_3_some`, `theorem_1_3_iff` | done |
| §2: \|A\| = ℵ1; a_α order preserving | ZFC | Paper `mk_eq_aleph_one`, `firstDiffLt_charSeq` | done |
| Fact 2.1 | ZFC | Paper `fact_2_1` | done |
| Fact 2.2 (corrected) | ZFC | Paper `fact_2_2` | done |
| T_A | ZFC | Paper `exists_lineTree'` | done |
| Fact 2.3 | ZFC | Paper `fact_2_3` | done |
| Fact 2.4 | ZFC | `NoSouslin.lean`: `fact_2_4`, `fact_2_4_tree`, `fact_2_4_iff` | open |
| (H); "(H) ⇒ no Souslin suborder" | ZFC | `Defs.lean`: `HypH`; `NoSouslin.lean`: `not_hasSouslinSuborder_of_hypH` | open |
| Definitions 3.1, 3.2 | — | `OrderCond`, `Respects`, `RespCond` | done |
| Lemma 3.3 | ZFC | Paper `lemma_3_3` | done |
| Standard form; Lemma 3.4 | (H) | `Lemma34.lean`: `IsStandardForm`, `exists_isStandardForm`, `lemma_3_4` | open |
| C^{2n} is a countable union of chains | ZFC | `CountrymanPowers.lean` | open |
| Definition 3.5; elementary ordinals; Q is c.c.c. | (H) | `Lemma34.lean`: `IsFastEnough`, `IsElementaryOrdinal`, `exists_club_isElementaryOrdinal`, `hasCCC_of_isFastEnough` | open |
| Lemma 3.6 | ZFC | `Lemma34.lean`: `lemma_3_6` | open |
| Club E_q fast enough for a sequence | (H) | `Lemma34.lean`: `exists_club_isFastEnoughFor` | open |
| Lemma 3.7, Remark 3.8, Δ-equivalence, Claim 3.9 | V[G] | replaced by `Univ.embedOfH` (Paper `embed_of_hypH`) | documented |
| Lemma 3.10 | ZFC | `Lemma310.lean`: `lemma_3_10_dom` (done), `lemma_3_10_range`, `lemma_3_10` | range half open |
| Lemma 3.11, Remark 3.12 | MA_ℵ1 / ZFC | `Lemma311.lean`: `lemma_3_11_printed` (done), `lemma_3_11_iso`, `lemma_3_11`, `remark_3_12` | open |
| §4: subtree; Definition 4.1 and remarks | ZFC | `IsSubtree`, `perp`; `Bookkeeping.lean`: `IsPredense`, `isSubtree_inter`, `isPredense_union_perp`, `subset_perp_perp` | done |
| ±F ⊆ ∓F^⊥ | ZFC | Paper `orientedFamily_orderDual_subset_perp'` | done |
| Theorems 4.2, 4.3; Lemma 4.4 | PFA | Paper `theorem_4_2`, `theorem_4_3`, `lemma_4_4`, `lemma_4_4'`, `downClosure_mem_orientedFamily'` | done (sequence trees) |
| §5: Φ : T → η_C | PFA | `Univ/Universality/` (repaired route) | done |
| Proposition 6.1 (corrected) | PFA | Paper `proposition_6_1` | done |
| Fragmented lines; rank | PFA | `IsFragmented`; `CRank.theorem_4_3` | done ([MR] version of the rank) |
| Conjecture 6.2 | PFA | Paper `conjecture_6_2` | done (Martinez-Ranero) |
| Conclusion of Thm 4.2 ⇒ no Kurepa trees | ZFC | `NoKurepa.lean`: `not_isKurepaNodeTree`, `not_isKurepaTree` | open |
| Consistency-strength remarks, open questions, footnote 1, Q^C bqo route | — | documented in Paper | N/A |

## Building

This needs the toolchain in `lean-toolchain` (Lean v4.36.0) and the two dependencies pinned in
`lakefile.toml`: PaperLib, and the MR package from its subdirectory
`journals/martinez-ranero-wqo-aronszajn-lines-2011`.

```sh
lake exe cache get   # Mathlib cache, if available
lake build Moore2009
```

To check a single file, run `lake env lean Moore2009/<File>.lean`.

## Conventions

The bridges to the MR package and PaperLib are listed at the top of `Moore2009/Paper.lean`.
These cover what "Aronszajn line" and "Countryman line" mean, how PFA and MA_ℵ1 are formalized,
how lines are enumerated by ω1, and the restriction of §4 to trees of sequences.
