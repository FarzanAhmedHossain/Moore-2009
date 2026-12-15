/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Countryman
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.DefsLine
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Order.Hom.Lex

/-!
# Helpers for Lemma 3.11: copies of `ℚ` and the lexicographic square

* `Moore2009.exists_ratEmbedding`: in a dense line without endpoints every point is the image
  of `0` under an order embedding of `ℚ`.
* `Moore2009.isAleph1Dense_lexSquare`, `Moore2009.isNonStationary_lexSquare`: the lexicographic
  square `C ×ₗ C` of an `ℵ₁`-dense non stationary line is again `ℵ₁`-dense and non stationary.
-/

@[expose] public section

universe u

namespace Moore2009

open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

/-! ### Copies of `ℚ` through a given point -/

/-- In a dense line without endpoints, every point `x` is `f 0` for an order embedding
`f : ℚ ↪o J`. -/
theorem exists_ratEmbedding (J : Type*) [LinearOrder J] [DenselyOrdered J] [NoMinOrder J]
    [NoMaxOrder J] (x : J) : ∃ f : ℚ ↪o J, f 0 = x := by
  have : Nontrivial (Set.Iio x) := by
    obtain ⟨y, hy⟩ := exists_lt x
    obtain ⟨z, hz⟩ := exists_lt y
    exact ⟨⟨⟨y, hy⟩, ⟨z, hz.trans hy⟩, fun h ↦ hz.ne' (congrArg Subtype.val h)⟩⟩
  have : Nontrivial (Set.Ioi x) := by
    obtain ⟨y, hy⟩ := exists_gt x
    obtain ⟨z, hz⟩ := exists_gt y
    exact ⟨⟨⟨y, hy⟩, ⟨z, hy.trans hz⟩, fun h ↦ hz.ne (congrArg Subtype.val h)⟩⟩
  obtain ⟨e₁⟩ := Order.embedding_from_countable_to_dense (Set.Iio (0 : ℚ)) (Set.Iio x)
  obtain ⟨e₂⟩ := Order.embedding_from_countable_to_dense (Set.Ioi (0 : ℚ)) (Set.Ioi x)
  let f : ℚ → J := fun q ↦
    if h : q < 0 then (e₁ ⟨q, h⟩).1 else if h' : 0 < q then (e₂ ⟨q, h'⟩).1 else x
  have hf₁ : ∀ q (h : q < 0), f q = (e₁ ⟨q, h⟩).1 := fun q h ↦ by simp [f, h]
  have hf₂ : ∀ q (h : 0 < q), f q = (e₂ ⟨q, h⟩).1 := fun q h ↦ by simp [f, h, h.not_gt]
  have hf₀ : f 0 = x := by simp [f]
  have hf : StrictMono f := by
    intro p q hpq
    rcases lt_trichotomy p 0 with hp | rfl | hp <;> rcases lt_trichotomy q 0 with hq | rfl | hq
    · rw [hf₁ p hp, hf₁ q hq]
      exact e₁.lt_iff_lt.mpr hpq
    · rw [hf₁ p hp, hf₀]
      exact (e₁ _).2
    · rw [hf₁ p hp, hf₂ q hq]
      exact (e₁ _).2.trans (e₂ _).2
    · exact absurd (hpq.trans hq) (lt_irrefl _)
    · exact absurd hpq (lt_irrefl _)
    · rw [hf₀, hf₂ q hq]
      exact (e₂ _).2
    · exact absurd (hp.trans (hpq.trans hq)) (lt_irrefl _)
    · exact absurd (hp.trans hpq) (lt_irrefl _)
    · rw [hf₂ p hp, hf₂ q hq]
      exact e₂.lt_iff_lt.mpr hpq
  exact ⟨OrderEmbedding.ofStrictMono f hf, hf₀⟩

/-- A copy of `ℚ` through `y > x₀` lying above `x₀`. -/
theorem exists_ratEmbedding_gt {X : Type*} [LinearOrder X] [DenselyOrdered X] [NoMinOrder X]
    [NoMaxOrder X] {x₀ y : X} (hy : x₀ < y) : ∃ f : ℚ ↪o X, f 0 = y ∧ ∀ q, x₀ < f q := by
  obtain ⟨f, hf⟩ := exists_ratEmbedding (Set.Ioi x₀) ⟨y, hy⟩
  exact ⟨f.trans (OrderEmbedding.subtype _), congrArg Subtype.val hf, fun q ↦ (f q).2⟩

/-- A copy of `ℚ` through `y < x₀` lying below `x₀`. -/
theorem exists_ratEmbedding_lt {X : Type*} [LinearOrder X] [DenselyOrdered X] [NoMinOrder X]
    [NoMaxOrder X] {x₀ y : X} (hy : y < x₀) : ∃ f : ℚ ↪o X, f 0 = y ∧ ∀ q, f q < x₀ := by
  obtain ⟨f, hf⟩ := exists_ratEmbedding (Set.Iio x₀) ⟨y, hy⟩
  exact ⟨f.trans (OrderEmbedding.subtype _), congrArg Subtype.val hf, fun q ↦ (f q).2⟩

/-! ### Lexicographic products -/

/-- A point between two points of one fibre of a lexicographic product lies in that fibre. -/
theorem mem_Icc_lex {A X : Type*} [LinearOrder A] [LinearOrder X] {a : A} {b b' : X}
    {z : A ×ₗ X} (h₁ : toLex (a, b) ≤ z) (h₂ : z ≤ toLex (a, b')) :
    (ofLex z).1 = a ∧ b ≤ (ofLex z).2 ∧ (ofLex z).2 ≤ b' := by
  obtain ⟨⟨c, d⟩, rfl⟩ := toLex.surjective z
  rw [Prod.Lex.toLex_le_toLex] at h₁ h₂
  simp only [ofLex_toLex]
  rcases h₁ with h₁ | ⟨rfl, h₁⟩ <;> rcases h₂ with h₂ | ⟨h₂e, h₂⟩
  · exact absurd (h₁.trans h₂) (lt_irrefl _)
  · exact absurd (h₂e ▸ h₁) (lt_irrefl _)
  · exact absurd h₂ (lt_irrefl _)
  · exact ⟨rfl, h₁, h₂⟩

/-- An uncountable set is nonempty. -/
theorem nonempty_of_not_countable {α : Type*} {s : Set α} (h : ¬ s.Countable) : s.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr (by rintro rfl; exact h Set.countable_empty)

variable {C : Type u} [LinearOrder C]

/-- An `ℵ₁`-dense line is densely ordered. -/
theorem denselyOrdered_of_isAleph1Dense (hd : IsAleph1Dense C) : DenselyOrdered C :=
  ⟨fun a b h ↦ nonempty_of_not_countable (hd.2.1 a b h)⟩

/-- An `ℵ₁`-dense line has no least element. -/
theorem noMinOrder_of_isAleph1Dense (hd : IsAleph1Dense C) : NoMinOrder C :=
  ⟨fun b ↦ nonempty_of_not_countable (hd.2.2.1 b)⟩

/-- An `ℵ₁`-dense line has no greatest element. -/
theorem noMaxOrder_of_isAleph1Dense (hd : IsAleph1Dense C) : NoMaxOrder C :=
  ⟨fun a ↦ nonempty_of_not_countable (hd.2.2.2 a)⟩

/-- The lexicographic square of an `ℵ₁`-dense line is `ℵ₁`-dense. -/
theorem isAleph1Dense_lexSquare (hd : IsAleph1Dense C) : IsAleph1Dense (C ×ₗ C) := by
  obtain ⟨hu, h1, h2, h3⟩ := hd
  have key : ∀ (S : Set (C ×ₗ C)) (a : C) (T : Set C), ¬ T.Countable →
      (∀ b ∈ T, toLex (a, b) ∈ S) → ¬ S.Countable := fun S a T hT hTS hS ↦
    hT ((hS.preimage (f := fun b ↦ toLex (a, b))
      (fun b b' h ↦ (Prod.ext_iff.mp (toLex.injective h)).2)).mono fun b hb ↦ hTS b hb)
  obtain ⟨a₀⟩ : Nonempty C := inferInstance
  refine ⟨not_countable_iff.mp fun h ↦ ?_, fun p q hpq ↦ ?_, fun q ↦ ?_, fun p ↦ ?_⟩
  · exact key Set.univ a₀ Set.univ (fun h' ↦ not_countable (Set.countable_univ_iff.mp h'))
      (fun _ _ ↦ trivial) (Set.to_countable _)
  · obtain ⟨⟨a, b⟩, rfl⟩ := toLex.surjective p
    obtain ⟨⟨a', b'⟩, rfl⟩ := toLex.surjective q
    rcases Prod.Lex.toLex_lt_toLex.mp hpq with h | ⟨rfl, h⟩
    · exact key _ a (Set.Ioi b) (h3 b) fun c hc ↦
        ⟨Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hc⟩),
          Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)⟩
    · exact key _ a (Set.Ioo b b') (h1 b b' h) fun c hc ↦
        ⟨Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hc.1⟩),
          Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hc.2⟩)⟩
  · obtain ⟨⟨a, b⟩, rfl⟩ := toLex.surjective q
    exact key _ a (Set.Iio b) (h2 b) fun c hc ↦
      Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hc⟩)
  · obtain ⟨⟨a, b⟩, rfl⟩ := toLex.surjective p
    exact key _ a (Set.Ioi b) (h3 b) fun c hc ↦
      Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hc⟩)

/-! ### Convex components -/

section Components

variable {L : Type*} [LinearOrder L] {s : Set L}

/-- If the component of `x ∈ s` has no least element, some `y < x` has `[y, x] ⊆ s`. -/
theorem exists_Icc_subset_of_not_isLeast {x : L} (hx : x ∈ s)
    (h : ¬ ∃ m, IsLeast (s.ordConnectedComponent x) m) : ∃ y < x, Set.Icc y x ⊆ s := by
  by_contra hc
  push Not at hc
  refine h ⟨x, Set.self_mem_ordConnectedComponent.mpr hx, fun y hy ↦ ?_⟩
  by_contra hyx
  push Not at hyx
  have := Set.mem_ordConnectedComponent.mp hy
  rw [Set.uIcc_of_ge hyx.le] at this
  exact hc y hyx this

/-- If the component of `x ∈ s` has no greatest element, some `y > x` has `[x, y] ⊆ s`. -/
theorem exists_Icc_subset_of_not_isGreatest {x : L} (hx : x ∈ s)
    (h : ¬ ∃ m, IsGreatest (s.ordConnectedComponent x) m) : ∃ y > x, Set.Icc x y ⊆ s := by
  by_contra hc
  push Not at hc
  refine h ⟨x, Set.self_mem_ordConnectedComponent.mpr hx, fun y hy ↦ ?_⟩
  by_contra hyx
  push Not at hyx
  have := Set.mem_ordConnectedComponent.mp hy
  rw [Set.uIcc_of_le hyx.le] at this
  exact hc y hyx this

/-- If every point of `s` has a closed interval of `s` ending at it, no component of `s` has a
least element. -/
theorem not_isLeast_of_forall (hloc : ∀ m ∈ s, ∃ y < m, Set.Icc y m ⊆ s) (x : L) :
    ¬ ∃ m, IsLeast (s.ordConnectedComponent x) m := by
  rintro ⟨m, hm, hmin⟩
  obtain ⟨y, hy, hys⟩ := hloc m (Set.ordConnectedComponent_subset hm)
  rw [Set.ordConnectedComponent_eq (Set.mem_ordConnectedComponent.mp hm)] at hmin
  have : y ∈ s.ordConnectedComponent m := by
    rw [Set.mem_ordConnectedComponent, Set.uIcc_of_ge hy.le]
    exact hys
  exact absurd (hmin this) hy.not_ge

/-- If every point of `s` has a closed interval of `s` starting at it, no component of `s` has a
greatest element. -/
theorem not_isGreatest_of_forall (hloc : ∀ m ∈ s, ∃ y > m, Set.Icc m y ⊆ s) (x : L) :
    ¬ ∃ m, IsGreatest (s.ordConnectedComponent x) m := by
  rintro ⟨m, hm, hmax⟩
  obtain ⟨y, hy, hys⟩ := hloc m (Set.ordConnectedComponent_subset hm)
  rw [Set.ordConnectedComponent_eq (Set.mem_ordConnectedComponent.mp hm)] at hmax
  have : y ∈ s.ordConnectedComponent m := by
    rw [Set.mem_ordConnectedComponent, Set.uIcc_of_le hy.le]
    exact hys
  exact absurd (hmax this) hy.not_ge

end Components

/-- The lexicographic square of an `ℵ₁`-dense non stationary line is non stationary, with the
filtration `D ξ × D ξ`. -/
theorem isNonStationary_lexSquare (hd : IsAleph1Dense C) (hC : IsNonStationary C) :
    IsNonStationary (C ×ₗ C) := by
  obtain ⟨D, hc, hm, hl, hu, hcomp⟩ := hC
  have := noMinOrder_of_isAleph1Dense hd
  have := noMaxOrder_of_isAleph1Dense hd
  have hall : ∀ c, ∃ ξ, c ∈ D ξ := fun c ↦ Set.mem_iUnion.mp (hu ▸ Set.mem_univ c)
  refine ⟨fun ξ ↦ {p | (ofLex p).1 ∈ D ξ ∧ (ofLex p).2 ∈ D ξ},
    fun ξ ↦ ((hc ξ).prod (hc ξ)).preimage ofLex.injective,
    fun ξ η h p hp ↦ ⟨hm h hp.1, hm h hp.2⟩, fun l hlim ↦ ?_, ?_, fun ξ x _ ↦ ?_⟩
  · refine Set.Subset.antisymm (fun p hp ↦ ?_)
      (Set.iUnion₂_subset fun ξ hξ p hp ↦ ⟨hm hξ.le hp.1, hm hξ.le hp.2⟩)
    obtain ⟨h1, h2⟩ := hp
    rw [hl l hlim] at h1 h2
    simp only [Set.mem_iUnion] at h1 h2
    obtain ⟨ξ₁, hξ₁, h1⟩ := h1
    obtain ⟨ξ₂, hξ₂, h2⟩ := h2
    simp only [Set.mem_iUnion]
    exact ⟨max ξ₁ ξ₂, max_lt hξ₁ hξ₂, hm (le_max_left _ _) h1, hm (le_max_right _ _) h2⟩
  · refine Set.eq_univ_of_forall fun p ↦ ?_
    obtain ⟨ξ₁, h1⟩ := hall (ofLex p).1
    obtain ⟨ξ₂, h2⟩ := hall (ofLex p).2
    exact Set.mem_iUnion.mpr
      ⟨max ξ₁ ξ₂, hm (le_max_left _ _) h1, hm (le_max_right _ _) h2⟩
  · refine ⟨not_isLeast_of_forall (fun m hm' ↦ ?_) x,
      not_isGreatest_of_forall (fun m hm' ↦ ?_) x⟩
    · obtain ⟨⟨a, b⟩, rfl⟩ := toLex.surjective m
      by_cases hb : b ∈ D ξ
      · have ha : a ∉ D ξ := fun ha ↦ hm' ⟨ha, hb⟩
        obtain ⟨b', hb'⟩ := exists_lt b
        refine ⟨toLex (a, b'), Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hb'⟩),
          fun z hz hzD ↦ ?_⟩
        obtain ⟨h1, -, -⟩ := mem_Icc_lex hz.1 hz.2
        exact ha (h1 ▸ hzD.1)
      · obtain ⟨b', hb', hsub⟩ := exists_Icc_subset_of_not_isLeast (s := (D ξ)ᶜ) hb
          (hcomp ξ b hb).1
        refine ⟨toLex (a, b'), Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hb'⟩),
          fun z hz hzD ↦ ?_⟩
        obtain ⟨-, h2, h3⟩ := mem_Icc_lex hz.1 hz.2
        exact hsub ⟨h2, h3⟩ hzD.2
    · obtain ⟨⟨a, b⟩, rfl⟩ := toLex.surjective m
      by_cases hb : b ∈ D ξ
      · have ha : a ∉ D ξ := fun ha ↦ hm' ⟨ha, hb⟩
        obtain ⟨b', hb'⟩ := exists_gt b
        refine ⟨toLex (a, b'), Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hb'⟩),
          fun z hz hzD ↦ ?_⟩
        obtain ⟨h1, -, -⟩ := mem_Icc_lex hz.1 hz.2
        exact ha (h1 ▸ hzD.1)
      · obtain ⟨b', hb', hsub⟩ := exists_Icc_subset_of_not_isGreatest (s := (D ξ)ᶜ) hb
          (hcomp ξ b hb).2
        refine ⟨toLex (a, b'), Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hb'⟩),
          fun z hz hzD ↦ ?_⟩
        obtain ⟨-, h2, h3⟩ := mem_Icc_lex hz.1 hz.2
        exact hsub ⟨h2, h3⟩ hzD.2

end Moore2009
