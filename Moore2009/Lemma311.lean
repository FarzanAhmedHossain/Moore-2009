/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.Lemma311.Basic
public import Moore2009.Thm11
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.CountrymanExistence
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.Main
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.NonStationary

/-!
# Moore 2009, Lemma 3.11 (`MA_ℵ₁`) and Remark 3.12 (ZFC)

J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131.

**Lemma 3.11** (`MA_ℵ₁`), as printed: if `C` is Countryman, there is an uncountable suborder
`C₀ ⊆ C` isomorphic to `C` such that every `x ∈ C ∖ C₀` lies in some `H ⊆ C` isomorphic to `ℚ`
no two elements of which have an element of `C₀` between them.

## Problems with the printed statement and its proof

1. *It is trivially true*: `C₀ = C` satisfies it vacuously (`Moore2009.lemma_3_11_printed`,
   proved in ZFC). What §5 actually uses is that `C₀` leaves room: each point of `C₀` has, on
   each side, a copy of `ℚ` outside `C₀` with no point of `C₀` in between. We record this as
   `Moore2009.IsRoomyCopy` and state the lemma in that form.
2. *The printed proof has a surjectivity gap* (critic finding). Moore's argument gives an
   embedding `g : C ×ₗ ℚ ↪o C` (`Moore2009.lemma_3_11_embedding`, from minimality of Countryman
   lines under `MA_ℵ₁`); with `C₀ = g[C × {0}]`, points of `C` outside the range of `g` get no
   `H` in general.
3. *The isomorphism `C ×ₗ ℚ ≃o C` cannot repair it*: when `C` is `ℵ₁`-dense, `C ×ₗ ℚ` has
   countable nonempty intervals, so `C ×ₗ ℚ` is never isomorphic to `C`
   (`Moore2009.not_nonempty_lexProd_rat_orderIso`). An earlier draft of this file stated
   `lemma_3_11_iso` as `Nonempty (C ×ₗ ℚ ≃o C)` under `ℵ₁`-density; that statement is false and
   has been replaced.

## The repair

For an `ℵ₁`-dense non stationary Countryman `C`, the lexicographic square `C ×ₗ C` is again
`ℵ₁`-dense, non stationary (`Moore2009.isAleph1Dense_lexSquare`,
`Moore2009.isNonStationary_lexSquare`) and Countryman (`IsCountryman.lexSquare`), and contains
`C`; so the isomorphism form of Theorem 1.1 (`Moore2009.theorem_1_1_of_orderEmbedding`) gives
`φ : C ×ₗ C ≃o C` (`Moore2009.lemma_3_11_iso`). Then `C₀ = φ[C × {c₀}]` works, the copies of `ℚ`
being taken inside the fibres `φ[{c} × (c₀, ∞)]` and `φ[{c} × (−∞, c₀)]`
(`Moore2009.isRoomyCopy_of_orderIso`). Every point of `C` is in the range of `φ`, which closes the
gap.

**Scope (a weakening).** `Moore2009.lemma_3_11` is proved only for `ℵ₁`-dense non stationary `C`;
the paper states the lemma for every Countryman `C`. The general case is **not formalized**:
Fact 2.3 gives an `ℵ₁`-dense non stationary Countryman suborder `S ⊆ C`, but the conclusion for
`S` does not transfer to `C` (`IsLemma311Pair` asks for `C₀ ≃o C`, and for an `H` around every
point of `C ∖ C₀`, including points outside `S`). What is proved for general `C` is the
relativized form `Moore2009.lemma_3_11_suborder` (a roomy copy inside some uncountable
`ℵ₁`-dense non stationary suborder of `C`). The interpretation `IsRoomyCopy` is our reading of
what §5 uses, not the printed conclusion.

**Remark 3.12** (ZFC): such a pair `C₀ ⊆ C` exists without `MA_ℵ₁`. We formalize it in the
existential reading, for *some* Countryman `C` (`Moore2009.remark_3_12`); the reading "for the
given `C`" is not formalized. The witness is `C = D ×ₗ ℚ` for a Countryman `D`: then
`ℚ ×ₗ ℚ ≃o ℚ` gives `C ×ₗ ℚ ≃o C`, and `isRoomyCopy_of_orderIso` applies with `x₀ = 0`.
-/

@[expose] public section

universe u

namespace Moore2009

open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

variable {C : Type u} [LinearOrder C]

/-- No element of `C₀` lies strictly between two elements of `H`. -/
def NoPointBetween (C₀ H : Set C) : Prop :=
  ∀ h ∈ H, ∀ h' ∈ H, ∀ z ∈ C₀, ¬ (h < z ∧ z < h')

/-- The conclusion of **Lemma 3.11** as printed: `C₀` is an uncountable suborder of `C`
isomorphic to `C`, and every `x ∈ C ∖ C₀` lies in a copy `H ⊆ C` of `ℚ` with no element of `C₀`
between two elements of `H`. -/
def IsLemma311Pair (C₀ : Set C) : Prop :=
  ¬ C₀.Countable ∧ Nonempty (C₀ ≃o C) ∧
    ∀ x ∉ C₀, ∃ H : Set C, x ∈ H ∧ Nonempty (H ≃o ℚ) ∧ NoPointBetween C₀ H

/-- The form of **Lemma 3.11** used in §5: `IsLemma311Pair C₀`, and moreover every `x ∈ C₀` has
copies `H⁺ > x` and `H⁻ < x` of `ℚ`, disjoint from `C₀`, with no element of `C₀` between `x` and
a point of `H⁺` (resp. `H⁻`). -/
def IsRoomyCopy (C₀ : Set C) : Prop :=
  IsLemma311Pair C₀ ∧ ∀ x ∈ C₀,
    (∃ H : Set C, Disjoint H C₀ ∧ Nonempty (H ≃o ℚ) ∧
      ∀ h ∈ H, x < h ∧ ∀ z ∈ C₀, ¬ (x < z ∧ z < h)) ∧
    (∃ H : Set C, Disjoint H C₀ ∧ Nonempty (H ≃o ℚ) ∧
      ∀ h ∈ H, h < x ∧ ∀ z ∈ C₀, ¬ (h < z ∧ z < x))

/-- **Lemma 3.11** as printed (Moore 2009) holds trivially, in ZFC, for any uncountable `C`: take
`C₀ = C`. See the module docstring. -/
theorem lemma_3_11_printed [Uncountable C] : ∃ C₀ : Set C, IsLemma311Pair C₀ :=
  ⟨Set.univ, Set.countable_univ_iff.not.mpr not_countable,
    ⟨OrderIso.Set.univ⟩, fun _ hx ↦ (hx (Set.mem_univ _)).elim⟩

/-! ### Roomy copies from an isomorphism `C ×ₗ X ≃o C` -/

section Roomy

variable {X : Type*} [LinearOrder X]

/-- No point of the fibre-`x₀` copy lies between two points of one fibre on one side of `x₀`. -/
theorem not_lt_lex_and_lt_lex {a c : C} {s₁ s₂ x₀ : X} (h : x₀ ≤ s₁ ∨ s₂ ≤ x₀) :
    ¬ (toLex (a, s₁) < toLex (c, x₀) ∧ toLex (c, x₀) < toLex (a, s₂)) := by
  rintro ⟨h₁, h₂⟩
  rw [Prod.Lex.toLex_lt_toLex] at h₁ h₂
  rcases h₁ with h₁ | ⟨h₁e, h₁⟩ <;> rcases h₂ with h₂ | ⟨h₂e, h₂⟩
  · exact absurd (h₁.trans h₂) (lt_irrefl _)
  · exact absurd (h₂e ▸ h₁) (lt_irrefl _)
  · exact absurd (h₁e ▸ h₂) (lt_irrefl _)
  · rcases h with h | h
    · exact absurd h₁ h.not_gt
    · exact absurd h₂ h.not_gt

variable [DenselyOrdered X] [NoMinOrder X] [NoMaxOrder X]

/-- A copy of `ℚ` inside the fibre `φ[{a} × X]`, through `φ (a, y)`, on the side of `x₀` where
`y` lies. -/
theorem exists_fibre_block (φ : C ×ₗ X ≃o C) (x₀ : X) (a : C) {y : X} (hy : y ≠ x₀) :
    ∃ H : Set C, φ (toLex (a, y)) ∈ H ∧ Nonempty (H ≃o ℚ) ∧
      ∀ h ∈ H, ∃ s, s ≠ x₀ ∧ (x₀ < s ↔ x₀ < y) ∧ h = φ (toLex (a, s)) := by
  let fib : X ↪o C ×ₗ X := OrderEmbedding.ofStrictMono (fun s ↦ toLex (a, s))
    fun _ _ h ↦ Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h⟩)
  have key : ∀ f : ℚ ↪o X, f 0 = y → (∀ q, f q ≠ x₀ ∧ (x₀ < f q ↔ x₀ < y)) →
      ∃ H : Set C, φ (toLex (a, y)) ∈ H ∧ Nonempty (H ≃o ℚ) ∧
        ∀ h ∈ H, ∃ s, s ≠ x₀ ∧ (x₀ < s ↔ x₀ < y) ∧ h = φ (toLex (a, s)) := by
    intro f hf0 hf
    let e : ℚ ↪o C := (f.trans fib).trans φ.toOrderEmbedding
    refine ⟨Set.range e, ⟨0, ?_⟩, ⟨e.orderIso.symm⟩, ?_⟩
    · change φ (toLex (a, f 0)) = _
      rw [hf0]
    · rintro _ ⟨q, rfl⟩
      exact ⟨f q, (hf q).1, (hf q).2, rfl⟩
  rcases hy.lt_or_gt with hy | hy
  · obtain ⟨f, hf0, hf⟩ := exists_ratEmbedding_lt hy
    exact key f hf0 fun q ↦ ⟨(hf q).ne, iff_of_false (hf q).not_gt hy.not_gt⟩
  · obtain ⟨f, hf0, hf⟩ := exists_ratEmbedding_gt hy
    exact key f hf0 fun q ↦ ⟨(hf q).ne', iff_of_true (hf q) hy⟩

/-- From an isomorphism `φ : C ×ₗ X ≃o C`, with `X` dense without endpoints, the copy
`φ[C × {x₀}]` of `C` is roomy (in particular it is a pair as in Lemma 3.11). -/
theorem isRoomyCopy_of_orderIso [Uncountable C] (φ : C ×ₗ X ≃o C) (x₀ : X) :
    IsRoomyCopy (Set.range fun c : C ↦ φ (toLex (c, x₀))) := by
  let g : C ↪o C := OrderEmbedding.ofStrictMono (fun c ↦ φ (toLex (c, x₀)))
    fun _ _ h ↦ φ.strictMono (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))
  change IsRoomyCopy (Set.range g)
  -- points of a block lie in one fibre, on one side of `x₀`
  have between : ∀ {a : C} {s₁ s₂ : X}, (x₀ ≤ s₁ ∨ s₂ ≤ x₀) → ∀ z ∈ Set.range g,
      ¬ (φ (toLex (a, s₁)) < z ∧ z < φ (toLex (a, s₂))) := by
    rintro a s₁ s₂ h _ ⟨c, rfl⟩ ⟨h₁, h₂⟩
    exact not_lt_lex_and_lt_lex h ⟨φ.lt_iff_lt.mp h₁, φ.lt_iff_lt.mp h₂⟩
  have disj : ∀ {a : C} {s : X}, s ≠ x₀ → φ (toLex (a, s)) ∉ Set.range g := by
    rintro a s hs ⟨c, hc⟩
    exact hs (Prod.ext_iff.mp (toLex.injective (φ.injective hc))).2.symm
  refine ⟨⟨fun h ↦ not_countable (α := C) ?_, ⟨g.orderIso.symm⟩, fun x hx ↦ ?_⟩,
    fun x hx ↦ ?_⟩
  · have := h.preimage g.injective
    rw [Set.preimage_range] at this
    exact Set.countable_univ_iff.mp this
  · obtain ⟨⟨a, y⟩, hp⟩ := toLex.surjective (φ.symm x)
    have hxy : x = φ (toLex (a, y)) := by rw [hp, φ.apply_symm_apply]
    subst hxy
    have hy : y ≠ x₀ := by
      rintro rfl
      exact hx ⟨a, rfl⟩
    obtain ⟨H, hxH, hHq, hH⟩ := exists_fibre_block φ x₀ a hy
    refine ⟨H, hxH, hHq, fun h hh h' hh' z hz ↦ ?_⟩
    obtain ⟨s, hs, hsy, rfl⟩ := hH h hh
    obtain ⟨s', hs', hsy', rfl⟩ := hH h' hh'
    refine between ?_ z hz
    by_cases hy' : x₀ < y
    · exact Or.inl (hsy.mpr hy').le
    · exact Or.inr (not_lt.mp (mt hsy'.mp hy'))
  · obtain ⟨a, rfl⟩ := hx
    constructor
    · obtain ⟨y, hy⟩ := exists_gt x₀
      obtain ⟨H, -, hHq, hH⟩ := exists_fibre_block φ x₀ a hy.ne'
      refine ⟨H, Set.disjoint_left.mpr fun h hh ↦ ?_, hHq, fun h hh ↦ ?_⟩
      · obtain ⟨s, hs, -, rfl⟩ := hH h hh
        exact disj hs
      · obtain ⟨s, -, hsy, rfl⟩ := hH h hh
        have hs : x₀ < s := hsy.mpr hy
        exact ⟨φ.lt_iff_lt.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hs⟩)),
          between (Or.inl le_rfl)⟩
    · obtain ⟨y, hy⟩ := exists_lt x₀
      obtain ⟨H, -, hHq, hH⟩ := exists_fibre_block φ x₀ a hy.ne
      refine ⟨H, Set.disjoint_left.mpr fun h hh ↦ ?_, hHq, fun h hh ↦ ?_⟩
      · obtain ⟨s, hs, -, rfl⟩ := hH h hh
        exact disj hs
      · obtain ⟨s, hs₀, hsy, rfl⟩ := hH h hh
        have hs : s < x₀ := lt_of_le_of_ne (not_lt.mp (mt hsy.mp hy.not_gt)) hs₀
        exact ⟨φ.lt_iff_lt.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hs⟩)),
          between (Or.inr le_rfl)⟩

end Roomy

/-! ### Lemma 3.11 -/

/-- Moore's construction for **Lemma 3.11** (`MA_ℵ₁`): a Countryman line `C` contains a copy of
`C ×ₗ ℚ` (minimality of the Countryman line `C ×ₗ ℚ`, applied to its suborder `C × {0}`). As
explained in the module docstring, this embedding alone does not give the lemma. -/
theorem lemma_3_11_embedding (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hC : IsCountryman C) : Nonempty (C ×ₗ ℚ ↪o C) := by
  let i : C ↪o C ×ₗ ℚ := OrderEmbedding.ofStrictMono (fun c ↦ toLex (c, (0 : ℚ)))
    fun _ _ h ↦ Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
  have := hC.uncountable
  have hS : Uncountable (Set.range i) := i.orderIso.toEquiv.uncountable_iff.mp inferInstance
  obtain ⟨g⟩ := mooreMinimality hMA _ hC.lexProd_rat _ hS
  exact ⟨g.trans i.orderIso.symm.toOrderEmbedding⟩

/-- For an `ℵ₁`-dense line `C`, `C ×ₗ ℚ` is not isomorphic to `C` (it has countable nonempty
intervals). This is why `lemma_3_11_iso` is stated with `C ×ₗ C`. -/
theorem not_nonempty_lexProd_rat_orderIso (hCd : IsAleph1Dense C) :
    ¬ Nonempty (C ×ₗ ℚ ≃o C) := by
  rintro ⟨ψ⟩
  have := hCd.1
  obtain ⟨c⟩ : Nonempty C := inferInstance
  have hlt : ψ (toLex (c, 0)) < ψ (toLex (c, 1)) :=
    ψ.lt_iff_lt.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, zero_lt_one⟩))
  refine hCd.2.1 _ _ hlt ?_
  rw [← ψ.image_Ioo]
  refine ((Set.countable_range fun r : ℚ ↦ toLex (c, r)).mono ?_).image _
  intro z hz
  obtain ⟨h, -, -⟩ := mem_Icc_lex hz.1.le hz.2.le
  exact ⟨(ofLex z).2, by rw [← h]; rfl⟩

/-- The repaired core of **Lemma 3.11** (`MA_ℵ₁`): an `ℵ₁`-dense non stationary Countryman line
`C` is isomorphic to its lexicographic square `C ×ₗ C` (by the isomorphism form of Theorem 1.1).
The skeleton's version `Nonempty (C ×ₗ ℚ ≃o C)` is false under these hypotheses
(`not_nonempty_lexProd_rat_orderIso`). -/
theorem lemma_3_11_iso (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C) :
    Nonempty (C ×ₗ C ≃o C) := by
  have := hCd.1
  obtain ⟨c₀⟩ : Nonempty C := inferInstance
  let f : C ↪o C ×ₗ C := OrderEmbedding.ofStrictMono (fun c ↦ toLex (c, c₀))
    fun _ _ h ↦ Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
  exact theorem_1_1_of_orderEmbedding hMA hC.lexSquare (isAleph1Dense_lexSquare hCd)
    (isNonStationary_lexSquare hCd hCns) hC hCd hCns f

/-- **Lemma 3.11** (Moore 2009; `MA_ℵ₁`), corrected: if `C` is an `ℵ₁`-dense non stationary
Countryman line, there is `C₀ ⊆ C` in the sense of `IsRoomyCopy` (in particular, as printed).
This is a weakened form: the paper assumes only that `C` is Countryman (see the module
docstring and `lemma_3_11_suborder`). -/
theorem lemma_3_11 (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C) :
    ∃ C₀ : Set C, IsRoomyCopy C₀ := by
  obtain ⟨φ⟩ := lemma_3_11_iso hMA hC hCd hCns
  have := hCd.1
  have := denselyOrdered_of_isAleph1Dense hCd
  have := noMinOrder_of_isAleph1Dense hCd
  have := noMaxOrder_of_isAleph1Dense hCd
  obtain ⟨c₀⟩ : Nonempty C := inferInstance
  exact ⟨_, isRoomyCopy_of_orderIso φ c₀⟩

/-- **Lemma 3.11** (`MA_ℵ₁`) for an arbitrary Countryman `C`, relativized: some uncountable
`ℵ₁`-dense non stationary suborder `S ⊆ C` (Fact 2.3) has a roomy copy `C₀ ⊆ S`. -/
theorem lemma_3_11_suborder (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hC : IsCountryman C) :
    ∃ S : Set C, ¬ S.Countable ∧ IsAleph1Dense S ∧ IsNonStationary S ∧
      ∃ C₀ : Set S, IsRoomyCopy C₀ := by
  obtain ⟨S, hS, hSd, hSns⟩ := exists_aleph1Dense_nonStationary hC.isAronszajnLine
  have hSu : Uncountable S := hSd.1
  have hSC : IsCountryman S := hC.of_orderEmbedding (OrderEmbedding.subtype _) hSu
  exact ⟨S, hS, hSd, hSns, lemma_3_11 hMA hSC hSd hSns⟩

/-- **Remark 3.12** (Moore 2009; ZFC), existential reading: without `MA_ℵ₁`, there is a
Countryman line `C` with a suborder `C₀` as in Lemma 3.11 (in the strong form `IsRoomyCopy`):
`C = D ×ₗ ℚ` for any Countryman `D`, using `ℚ ×ₗ ℚ ≃o ℚ`. The reading "for the given Countryman
`C`" is not formalized. -/
theorem remark_3_12 :
    ∃ (C : Type u) (_ : LinearOrder C), IsCountryman C ∧ ∃ C₀ : Set C, IsRoomyCopy C₀ := by
  obtain ⟨D, _, hD⟩ := exists_isCountryman.{u}
  have : Countable (ℚ ×ₗ ℚ) := Countable.of_equiv _ toLex
  obtain ⟨ψ⟩ := Order.iso_of_countable_dense (ℚ ×ₗ ℚ) ℚ
  let φ : (D ×ₗ ℚ) ×ₗ ℚ ≃o D ×ₗ ℚ :=
    (Prod.Lex.prodLexAssoc D ℚ ℚ).trans (Prod.Lex.prodLexCongr (OrderIso.refl D) ψ)
  have := hD.lexProd_rat.uncountable
  exact ⟨D ×ₗ ℚ, inferInstance, hD.lexProd_rat, _, isRoomyCopy_of_orderIso φ 0⟩

end Moore2009
