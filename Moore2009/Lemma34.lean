/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.Defs
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.RespPoset
public import PaperLib.SetTheory.CumulativeHierarchy.Hereditarily
public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.SetTheory.ZFC.Ordinal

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
  Fact 2.4).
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

/-- A sequence `⟨q_ξ : ξ < ω₁⟩` of finite partial maps `A → C` (given by their graphs) is
**disjoint** if distinct terms have disjoint domains and disjoint ranges. -/
def IsDisjointSeq (q : Omega1.{u} → Finset (A × C)) : Prop :=
  ∀ ξ η, ξ ≠ η → ∀ p ∈ q ξ, ∀ p' ∈ q η, p.1 ≠ p'.1 ∧ p.2 ≠ p'.2

/-- **Standard form** (Moore 2009, proof of Lemma 3.4): the subsequence `⟨q_ξ : ξ ∈ Γ⟩` is in
standard form with uniform size `n`, witnessed by `γ` and by the enumerations `pt ξ : Fin n → A × C`
of the graphs (`pt ξ i = (ξ_i, q_ξ(ξ_i))`, with `ξ_i` the `i`-th `<_A`-least element of `dom q_ξ`):
1. `|dom q_ξ| = n` for `ξ ∈ Γ`;
2. `γ < min Γ`, and if `ξ ∈ Γ`, `α ≠ α'` in `dom q_ξ` and `Δ_A(α,α') < ξ`, then
   `Δ_A(α,α') < γ` and `Δ_C(q_ξ(α), q_ξ(α')) < γ`;
3. if `ξ < η` are in `Γ` and `i < n`, then `γ < Δ_A(ξ_i, η_i) < ξ` and
   `γ < Δ_C(q_ξ(ξ_i), q_η(η_i)) < ξ`;
4. if `ξ < η` are in `Γ`, every ordinal mentioned in `q_ξ` is below every ordinal mentioned in
   `q_η` (ordinals of points of `A` and `C` are read through `ιA`, `ιC`). -/
structure IsStandardForm (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u})
    (q : Omega1.{u} → Finset (A × C)) (Γ : Set Omega1.{u}) (n : ℕ) (γ : Omega1.{u})
    (pt : Omega1.{u} → Fin n → A × C) : Prop where
  /-- `pt ξ` enumerates the graph of `q_ξ` in the `<_A`-order of the domain. -/
  enum : ∀ ξ ∈ Γ, (∀ i, pt ξ i ∈ q ξ) ∧ (∀ p ∈ q ξ, ∃ i, pt ξ i = p) ∧
    StrictMono fun i ↦ (pt ξ i).1
  /-- (2), first half: `γ < min Γ`. -/
  lt_min : ∀ ξ ∈ Γ, γ < ξ
  /-- (2): small splitting levels inside one `q_ξ` are below `γ`, on both sides. -/
  inner : ∀ ξ ∈ Γ, ∀ i j, i ≠ j → deltaA ιA (pt ξ i).1 (pt ξ j).1 < ξ →
    deltaA ιA (pt ξ i).1 (pt ξ j).1 < γ ∧ deltaA ιC (pt ξ i).2 (pt ξ j).2 < γ
  /-- (3): corresponding points of two terms split strictly between `γ` and `ξ`, on both sides. -/
  cross : ∀ ξ ∈ Γ, ∀ η ∈ Γ, ξ < η → ∀ i,
    (γ < deltaA ιA (pt ξ i).1 (pt η i).1 ∧ deltaA ιA (pt ξ i).1 (pt η i).1 < ξ) ∧
    (γ < deltaA ιC (pt ξ i).2 (pt η i).2 ∧ deltaA ιC (pt ξ i).2 (pt η i).2 < ξ)
  /-- (4): the ordinals mentioned in `q_ξ` are below those mentioned in `q_η`. -/
  increasing : ∀ ξ ∈ Γ, ∀ η ∈ Γ, ξ < η → ∀ p ∈ q ξ, ∀ p' ∈ q η,
    max (ιA p.1) (ιC p.2) < min (ιA p'.1) (ιC p'.2)

/-- The refinement claim in the proof of **Lemma 3.4** (Moore 2009; uses (H) and Fact 2.4): every
disjoint `ω₁`-sequence of elements of `Q₀` has an uncountable subsequence in standard form. -/
theorem exists_isStandardForm (hA : Order.IsAronszajnLine A) (hC : IsCountryman C)
    (hH : HypH A C) (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u})
    (q : Omega1.{u} → Finset (A × C)) (hq : ∀ ξ, OrderCond (q ξ)) (hdisj : IsDisjointSeq q) :
    ∃ (Γ : Set Omega1.{u}) (n : ℕ) (γ : Omega1.{u}) (pt : Omega1.{u} → Fin n → A × C),
      ¬ Γ.Countable ∧ IsStandardForm ιA ιC q Γ n γ pt := by
  sorry

/-- **Lemma 3.4** (Moore 2009; (H)): if `⟨q_ξ : ξ < ω₁⟩` are elements of `Q₀` which all respect a
fixed club `E`, then there is an uncountable `Γ ⊆ ω₁` such that `q_ξ ∪ q_η ∈ Q₀` for all `ξ ≠ η` in
`Γ`. -/
theorem lemma_3_4 (hA : Order.IsAronszajnLine A) (hC : IsCountryman C) (hH : HypH A C)
    (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u}) {E : Set Omega1.{u}} (hE : IsClub E)
    (q : Omega1.{u} → Finset (A × C)) (hq : ∀ ξ, OrderCond (q ξ))
    (hqE : ∀ ξ, ∀ ε ∈ E, Respects ιA ιC (q ξ) ε) :
    ∃ Γ : Set Omega1.{u}, ¬ Γ.Countable ∧ ∀ ξ ∈ Γ, ∀ η ∈ Γ, ξ ≠ η → OrderCond (q ξ ∪ q η) := by
  sorry

/-- **Definition 3.5** (Moore 2009), "fast enough": a club `E` is fast enough for `A` and `C`
(with respect to the enumerations `ιA`, `ιC`) if whenever `⟨q_ξ : ξ < ω₁⟩` is a sequence of disjoint
elements of `Q₀` which respect `E`, and `α < ω₁`, there are `ξ ≠ η` greater than `α` such that
`q_ξ ∪ q_η` respects `E`. -/
def IsFastEnough (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u}) (E : Set Omega1.{u}) : Prop :=
  ∀ q : Omega1.{u} → Finset (A × C), (∀ ξ, OrderCond (q ξ)) → IsDisjointSeq q →
    (∀ ξ, ∀ ε ∈ E, Respects ιA ιC (q ξ) ε) →
    ∀ α : Omega1.{u}, ∃ ξ η, α < ξ ∧ α < η ∧ ξ ≠ η ∧ ∀ ε ∈ E, Respects ιA ιC (q ξ ∪ q η) ε

/-- The claim after **Definition 3.5** (Moore 2009; (H)): if `E` is a club which is fast enough for
`A` and `C`, then `Q` (the conditions of `Q₀` respecting every element of `E`) satisfies the
countable chain condition. Moore also assumes that `E` consists of elementary ordinals; that
hypothesis is not used for the c.c.c. -/
theorem hasCCC_of_isFastEnough (hA : Order.IsAronszajnLine A) (hC : IsCountryman C)
    (hH : HypH A C) (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u}) {E : Set Omega1.{u}}
    (hE : IsClub E) (hfast : IsFastEnough ιA ιC E) :
    Order.HasCountableChainCondition (RespCond ιA ιC E) := by
  sorry

/-- **Lemma 3.6** (Moore 2009; ZFC): if `A` is Countryman and `C` is isomorphic to a suborder of
`A`, then there is a club `E` which is fast enough for `A` and `C`. -/
theorem lemma_3_6 (hA : IsCountryman A) (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u})
    (f : C ↪o A) : ∃ E : Set Omega1.{u}, IsClub E ∧ IsFastEnough ιA ιC E := by
  sorry

/-- A club `E` is **fast enough for the sequence** `⟨q_ξ : ξ ∈ Γ⟩` (Moore 2009, proof of
Lemma 3.7 / Remark 3.8): if every `q_ξ`, `ξ ∈ Γ`, respects `E`, then for every `α < ω₁` there are
`ξ ≠ η` in `Γ` above `α` such that `q_ξ ∪ q_η` respects `E` (Definition 3.5 for one sequence). -/
def IsFastEnoughFor (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u}) (E : Set Omega1.{u})
    (q : Omega1.{u} → Finset (A × C)) (Γ : Set Omega1.{u}) : Prop :=
  (∀ ξ ∈ Γ, ∀ ε ∈ E, Respects ιA ιC (q ξ) ε) →
    ∀ α : Omega1.{u}, ∃ ξ ∈ Γ, ∃ η ∈ Γ, α < ξ ∧ α < η ∧ ξ ≠ η ∧
      ∀ ε ∈ E, Respects ιA ιC (q ξ ∪ q η) ε

/-- Moore 2009, end of the proof of Lemma 3.7 / Remark 3.8 ((H)): for a sequence
`⟨q_ξ : ξ ∈ Γ⟩` of disjoint elements of `Q₀` in standard form there is a club `E_q⃗` which is fast
enough for it, in the robust form used there: every club `E` with `E ∖ E_q⃗` countable is fast
enough for the sequence. -/
theorem exists_club_isFastEnoughFor (hA : Order.IsAronszajnLine A) (hC : IsCountryman C)
    (hH : HypH A C) (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u})
    (q : Omega1.{u} → Finset (A × C)) (hq : ∀ ξ, OrderCond (q ξ)) (hdisj : IsDisjointSeq q)
    {Γ : Set Omega1.{u}} {n : ℕ} {γ : Omega1.{u}} {pt : Omega1.{u} → Fin n → A × C}
    (hΓ : ¬ Γ.Countable) (hsf : IsStandardForm ιA ιC q Γ n γ pt) :
    ∃ Eq : Set Omega1.{u}, IsClub Eq ∧
      ∀ E : Set Omega1.{u}, IsClub E → (E \ Eq).Countable → IsFastEnoughFor ιA ιC E q Γ := by
  sorry

end Sequences

/-! ### Elementary ordinals (Definition 3.5) -/

section Elementary

/-- The first-order language of set theory: no function symbols and one binary relation symbol
(`∈`). The relation symbols of arity `n` are the proofs of `n = 2`. -/
def setLang : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations n := PLift (n = 2)

/-- The underlying set of `H(ω₂)`: the `ZFSet`s hereditarily of cardinality `< ℵ₂` (PaperLib's
`ZFSet.hereditarilyLt`). -/
abbrev HOmega2 : Type (u + 1) := {x : ZFSet.{u} // x ∈ ZFSet.hereditarilyLt (Cardinal.aleph 2)}

/-- `H(ω₂)` as a structure for the language of set theory, interpreting the relation symbol by
`∈`. -/
instance : setLang.Structure HOmega2.{u} where
  funMap {_} f _ := Empty.elim f
  RelMap {n} r xs := (xs ⟨0, by have := r.down; omega⟩).1 ∈ (xs ⟨1, by have := r.down; omega⟩).1

/-- The von Neumann ordinal of `α < ω₁`, as a `ZFSet`. -/
noncomputable def ordCode (α : Omega1.{u}) : ZFSet.{u} :=
  Ordinal.toZFSet (Ordinal.ToType.toOrd α : Ordinal.{u})

/-- The ordering on `ω₁` transported from a line `L` along `ι : L ≃ ω₁`, as the `ZFSet` of ordered
pairs `(ι x, ι y)` of von Neumann ordinals with `x < y` in `L` (Moore's `A` "on the underlying set
`ω₁`"). -/
noncomputable def orderCode {L : Type u} [LinearOrder L] (ι : L ≃ Omega1.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun a b ↦ ∃ x y : L, x < y ∧ a = ordCode (ι x) ∧ b = ordCode (ι y))
    (Ordinal.toZFSet (Cardinal.aleph 1).ord) (Ordinal.toZFSet (Cardinal.aleph 1).ord)

/-- **Definition 3.5** (Moore 2009), elementary ordinals: `ν < ω₁` is elementary for `A` and `C`
iff there is a countable elementary submodel `N` of `H(ω₂)` such that `A` and `C` (coded by
`orderCode ιA`, `orderCode ιC`) are in `N` and `ν = N ∩ ω₁`. -/
def IsElementaryOrdinal {A C : Type u} [LinearOrder A] [LinearOrder C] (ιA : A ≃ Omega1.{u})
    (ιC : C ≃ Omega1.{u}) (ν : Omega1.{u}) : Prop :=
  ∃ N : setLang.ElementarySubstructure HOmega2.{u}, Countable N ∧
    (∃ a ∈ N, a.1 = orderCode ιA) ∧ (∃ c ∈ N, c.1 = orderCode ιC) ∧
    ∀ α : Omega1.{u}, α < ν ↔ ∃ x ∈ N, x.1 = ordCode α

/-- The elementary ordinals for `A` and `C` contain a club (the standard fact behind Moore's use of
clubs of elementary ordinals; ZFC). -/
theorem exists_club_isElementaryOrdinal {A C : Type u} [LinearOrder A] [LinearOrder C]
    (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u}) :
    ∃ E : Set Omega1.{u}, IsClub E ∧ ∀ ν ∈ E, IsElementaryOrdinal ιA ιC ν := by
  sorry

end Elementary

end Moore2009
