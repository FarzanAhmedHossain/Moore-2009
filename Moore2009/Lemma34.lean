/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.Lemma34.Defs
public import Moore2009.Lemma34.Lemma36
public import Moore2009.Lemma34.FastFor
public import Moore2009.Lemma34.StandardForm
public import Moore2009.Lemma34.Proof
public import Moore2009.Lemma34.Elementary

/-!
# Moore 2009, §3: standard form, Lemma 3.4, Definition 3.5, the c.c.c. of `Q`, Lemma 3.6

J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131, §3.

Throughout, `A` and `C` are lines with enumerations `ιA : A ≃ ω₁`, `ιC : C ≃ ω₁` (Moore takes
`A`, `C` to be orderings on `ω₁` itself).

* **Definition 3.1** (`Q₀`): a finite set `q ⊆ A × C` is a condition of `Q₀` iff it is the graph of
  an order preserving finite partial map; this is the MR package's `Univ.Minimality.OrderCond q`
  (`p.1 < p'.1 ↔ p.2 < p'.2` for `p, p' ∈ q`, which forces `q` to be the graph of an injective
  order preserving map). Moore's `Q` (conditions respecting every element of a club `E`) is the MR
  package's `Univ.Minimality.RespCond ιA ιC E`, ordered by reverse inclusion.
* `Moore2009.IsDisjointSeq q`: a sequence of "disjoint" elements of `Q₀`. We read disjointness as
  disjointness of the supports: distinct terms have disjoint domains and disjoint ranges.
* `Moore2009.IsStandardForm`: Moore's "standard form (with uniform size `n`)", items (1)–(4).
* `Moore2009.exists_isStandardForm`: the refinement claim in the proof of Lemma 3.4 (uses (H) and
  Fact 2.4), for sequences respecting a club (a hypothesis added to the original statement, which
  is false without it; see its docstring).
* `Moore2009.lemma_3_4`: **Lemma 3.4** ((H)).
* `Moore2009.IsFastEnough`: **Definition 3.5**, "fast enough".
* `Moore2009.IsElementaryOrdinal`: **Definition 3.5**, elementary ordinals, with countable
  elementary submodels of `H(ω₂)` taken literally: Mathlib's first-order `ElementarySubstructure`
  for the language `{∈}` on the transitive set `H(ω₂)` of `ZFSet`s (PaperLib's `H_ ℵ₂`), and `A`,
  `C` coded by the `ZFSet`s of pairs of von Neumann ordinals `{(ιA x, ιA y) : x <_A y}`.
* `Moore2009.exists_club_isElementaryOrdinal`: the elementary ordinals contain a club (standard).
* `Moore2009.hasCCC_of_isFastEnough`: the claim after Definition 3.5 that `Q` is c.c.c. (stated
  without the unused hypothesis that `E` consists of elementary ordinals).
* `Moore2009.lemma_3_6`: **Lemma 3.6**.

The definitions are in `Moore2009/Lemma34/Defs.lean` and the proofs in the other modules of
`Moore2009/Lemma34/`.

* `Moore2009.IsFastEnoughFor`, `Moore2009.exists_club_isFastEnoughFor`: the claim at the end of
  the proof of Lemma 3.7 / Remark 3.8 that every sequence in standard form has a club `E_q⃗` fast
  enough for it. We state it in the form in which Moore uses it: every club `E` with `E ∖ E_q⃗`
  countable is fast enough for the sequence. The rest of that proof (generic extensions by
  σ-closed forcing, Claim 3.9) is discussed in `Moore2009/Paper.lean`.
-/

@[expose] public section

universe u

namespace Moore2009

open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

section Sequences

variable {A C : Type u} [LinearOrder A] [LinearOrder C]

/-- The refinement claim in the proof of **Lemma 3.4** (Moore 2009; uses (H) and Fact 2.4): every
disjoint `ω₁`-sequence of elements of `Q₀` **which all respect a club `E`** has an uncountable
subsequence in standard form.

*Statement change.* The original skeleton omitted the hypotheses `hE`, `hqE` (respect of a club
`E`). Without them the statement is false: the `C`-half of item (2) can fail for every uncountable
`Γ`, e.g. for `q_ξ = {(a_ξ, c_ξ), (a'_ξ, c'_ξ)}` order preserving with `Δ_A(a_ξ, a'_ξ)` bounded
and `Δ_C(c_ξ, c'_ξ) ≥ ξ` (such sequences exist for Aronszajn `A`, `C`). Moore only refines
sequences whose terms respect a club (in Lemma 3.4 and at the end of the proof of Lemma 3.7), so
the added hypotheses are faithful to the paper's use. -/
theorem exists_isStandardForm (hA : Order.IsAronszajnLine A) (hC : IsCountryman C)
    (hH : HypH A C) (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u})
    (q : Omega1.{u} → Finset (A × C)) (hq : ∀ ξ, OrderCond (q ξ)) (hdisj : IsDisjointSeq q)
    {E : Set Omega1.{u}} (hE : IsClub E) (hqE : ∀ ξ, ∀ ε ∈ E, Respects ιA ιC (q ξ) ε) :
    ∃ (Γ : Set Omega1.{u}) (n : ℕ) (γ : Omega1.{u}) (pt : Omega1.{u} → Fin n → A × C),
      ¬ Γ.Countable ∧ IsStandardForm ιA ιC q Γ n γ pt := by
  obtain ⟨Γ, n, γ, pt, hΓ, -, hsf⟩ :=
    exists_isStandardForm_of_respects hA hC hH ιA ιC q hq hdisj hE hqE
  exact ⟨Γ, n, γ, pt, hΓ, hsf⟩

/-- **Lemma 3.4** (Moore 2009; (H)): if `⟨q_ξ : ξ < ω₁⟩` are elements of `Q₀` which all respect a
fixed club `E`, then there is an uncountable `Γ ⊆ ω₁` such that `q_ξ ∪ q_η ∈ Q₀` for all `ξ ≠ η` in
`Γ`. -/
theorem lemma_3_4 (hA : Order.IsAronszajnLine A) (hC : IsCountryman C) (hH : HypH A C)
    (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u}) {E : Set Omega1.{u}} (hE : IsClub E)
    (q : Omega1.{u} → Finset (A × C)) (hq : ∀ ξ, OrderCond (q ξ))
    (hqE : ∀ ξ, ∀ ε ∈ E, Respects ιA ιC (q ξ) ε) :
    ∃ Γ : Set Omega1.{u}, ¬ Γ.Countable ∧ ∀ ξ ∈ Γ, ∀ η ∈ Γ, ξ ≠ η → OrderCond (q ξ ∪ q η) :=
  lemma_3_4_of_hypH hA hC hH ιA ιC hE q hq hqE

/-- The claim after **Definition 3.5** (Moore 2009; (H)): if `E` is a club which is fast enough for
`A` and `C`, then `Q` (the conditions of `Q₀` respecting every element of `E`) satisfies the
countable chain condition. Moore also assumes that `E` consists of elementary ordinals; that
hypothesis is not used for the c.c.c. -/
theorem hasCCC_of_isFastEnough (hA : Order.IsAronszajnLine A) (hC : IsCountryman C)
    (hH : HypH A C) (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u}) {E : Set Omega1.{u}}
    (hE : IsClub E) (hfast : IsFastEnough ιA ιC E) :
    Order.HasCountableChainCondition (RespCond ιA ιC E) :=
  hasCCC_of_isFastEnough' hA hC hH ιA ιC hE hfast

/-- **Lemma 3.6** (Moore 2009; ZFC): if `A` is Countryman and `C` is isomorphic to a suborder of
`A`, then there is a club `E` which is fast enough for `A` and `C`. -/
theorem lemma_3_6 (hA : IsCountryman A) (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u})
    (f : C ↪o A) : ∃ E : Set Omega1.{u}, IsClub E ∧ IsFastEnough ιA ιC E :=
  exists_club_isFastEnough hA ιA ιC f

/-- Moore 2009, end of the proof of Lemma 3.7 / Remark 3.8 ((H)): for a sequence
`⟨q_ξ : ξ ∈ Γ⟩` of disjoint elements of `Q₀` in standard form there is a club `E_q⃗` which is fast
enough for it, in the robust form used there: every club `E` with `E ∖ E_q⃗` countable is fast
enough for the sequence. The hypothesis (H) (`_hH`) is not needed for this step: it only enters
through the standard form, which is assumed. -/
theorem exists_club_isFastEnoughFor (hA : Order.IsAronszajnLine A) (hC : IsCountryman C)
    (_hH : HypH A C) (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u})
    (q : Omega1.{u} → Finset (A × C)) (hq : ∀ ξ, OrderCond (q ξ)) (hdisj : IsDisjointSeq q)
    {Γ : Set Omega1.{u}} {n : ℕ} {γ : Omega1.{u}} {pt : Omega1.{u} → Fin n → A × C}
    (hΓ : ¬ Γ.Countable) (hsf : IsStandardForm ιA ιC q Γ n γ pt) :
    ∃ Eq : Set Omega1.{u}, IsClub Eq ∧
      ∀ E : Set Omega1.{u}, IsClub E → (E \ Eq).Countable → IsFastEnoughFor ιA ιC E q Γ :=
  exists_club_isFastEnoughFor_of_isStandardForm hA hC.isAronszajnLine ιA ιC q hq hdisj hΓ hsf

end Sequences

/-! ### Elementary ordinals (Definition 3.5) -/

section Elementary

/-- The elementary ordinals for `A` and `C` contain a club (the standard fact behind Moore's use of
clubs of elementary ordinals; ZFC). -/
theorem exists_club_isElementaryOrdinal {A C : Type u} [LinearOrder A] [LinearOrder C]
    (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u}) :
    ∃ E : Set Omega1.{u}, IsClub E ∧ ∀ ν ∈ E, IsElementaryOrdinal ιA ιC ν :=
  exists_club_isElementaryOrdinal' ιA ιC

end Elementary

end Moore2009
