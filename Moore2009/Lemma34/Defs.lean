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
# Moore 2009, §3: the definitions of `Moore2009/Lemma34.lean`

The notions of §3 used by Lemma 3.4, Definition 3.5 and the proof of Lemma 3.7: disjoint
sequences, standard form, "fast enough" (for all sequences and for one sequence), and elementary
ordinals. See `Moore2009/Lemma34.lean` for the discussion and the statements.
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

/-- **Definition 3.5** (Moore 2009), "fast enough": a club `E` is fast enough for `A` and `C`
(with respect to the enumerations `ιA`, `ιC`) if whenever `⟨q_ξ : ξ < ω₁⟩` is a sequence of disjoint
elements of `Q₀` which respect `E`, and `α < ω₁`, there are `ξ ≠ η` greater than `α` such that
`q_ξ ∪ q_η` respects `E`.

Interpretation: "disjoint" is read as disjointness of supports (`IsDisjointSeq`: disjoint
domains and disjoint ranges). Under the weaker reading "disjoint as sets of pairs", the quantifier
would range over more sequences and the property would be stronger. Lemma 3.6
(`lemma_3_6`) and the c.c.c. of `Q` (`hasCCC_of_isFastEnough`) are both proved for the reading
used here. -/
def IsFastEnough (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u}) (E : Set Omega1.{u}) : Prop :=
  ∀ q : Omega1.{u} → Finset (A × C), (∀ ξ, OrderCond (q ξ)) → IsDisjointSeq q →
    (∀ ξ, ∀ ε ∈ E, Respects ιA ιC (q ξ) ε) →
    ∀ α : Omega1.{u}, ∃ ξ η, α < ξ ∧ α < η ∧ ξ ≠ η ∧ ∀ ε ∈ E, Respects ιA ιC (q ξ ∪ q η) ε

/-- A club `E` is **fast enough for the sequence** `⟨q_ξ : ξ ∈ Γ⟩` (Moore 2009, proof of
Lemma 3.7 / Remark 3.8): if every `q_ξ`, `ξ ∈ Γ`, respects `E`, then for every `α < ω₁` there are
`ξ ≠ η` in `Γ` above `α` such that `q_ξ ∪ q_η` respects `E` (Definition 3.5 for one sequence). -/
def IsFastEnoughFor (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u}) (E : Set Omega1.{u})
    (q : Omega1.{u} → Finset (A × C)) (Γ : Set Omega1.{u}) : Prop :=
  (∀ ξ ∈ Γ, ∀ ε ∈ E, Respects ιA ιC (q ξ) ε) →
    ∀ α : Omega1.{u}, ∃ ξ ∈ Γ, ∃ η ∈ Γ, α < ξ ∧ α < η ∧ ξ ≠ η ∧
      ∀ ε ∈ E, Respects ιA ιC (q ξ ∪ q η) ε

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

end Elementary

end Moore2009
