/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.DefsTree
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.MooreLine
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.CountrymanExistence

/-!
# Moore 2009: small items (§1 basis remark, abstract, Definition 4.1 and the remarks after it)

J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131.

* §1: "the Aronszajn lines cannot have a single element basis"
  (`Moore2009.not_exists_one_element_basis`).
* Abstract and §1: `η_C` is the direct limit of finite lexicographic powers. With
  `ζ_C = −C ⊕ {0} ⊕ C`, the sequences of `η_C` vanishing from `N` on form a suborder
  `Moore2009.etaLevel C N`, which is isomorphic to the lexicographic power `ζ_C^N`; these levels
  increase and exhaust `η_C`, and the isomorphisms are compatible with the canonical embeddings
  `ζ_C^N → ζ_C^{N+1}` (append `0`). The abstract describes the same limit through the products
  `C × (−C) × … × (±C)`; we state the `ζ_C^N` form, which is the paper's definition of `η_C`.
  The MR package keeps its own levels private, so they are redefined here.
* Definition 4.1: `Moore2009.IsPredense` and the parenthetical remark that an uncountable
  intersection of subtrees is a subtree (`Moore2009.isSubtree_inter`); the remarks after it:
  `F ∪ F^⊥` is predense (`Moore2009.isPredense_union_perp`) and `F ⊆ (F^⊥)^⊥`
  (`Moore2009.subset_perp_perp`). Subtrees and `F^⊥` are the MR package's `Univ.IsSubtree` and
  `Univ.perp`, for trees of sequences `T ⊆ β^{<ω₁}`.
-/

@[expose] public section

universe u

namespace Moore2009

open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

/-! ### §1: no one-element basis -/

/-- Moore 2009, §1 (ZFC): the Aronszajn lines have no single element basis, i.e. no Aronszajn
line embeds into every Aronszajn line. (A Countryman line `C` and its reverse `−C` are Aronszajn,
and no uncountable order embeds into both.) -/
theorem not_exists_one_element_basis :
    ¬ ∃ (B : Type u) (_ : LinearOrder B), Order.IsAronszajnLine B ∧
      ∀ (A : Type u) [LinearOrder A], Order.IsAronszajnLine A → Nonempty (B ↪o A) := by
  rintro ⟨B, _, hB, h⟩
  obtain ⟨C, _, hC⟩ := exists_isCountryman.{u}
  obtain ⟨f⟩ := h C hC.isAronszajnLine
  obtain ⟨g⟩ := h Cᵒᵈ hC.orderDual.isAronszajnLine
  have hBc := hC.countable_of_orderEmbedding_of_orderEmbedding_orderDual f g
  exact not_countable_iff.mpr hB.uncountable hBc

/-! ### The abstract: `η_C` as a direct limit -/

section Eta

variable (C : Type u)

/-- The `N`-th level of `η_C`: the sequences vanishing from `N` on. -/
def etaLevel (N : ℕ) : Set (MooreEta C) :=
  {f | ∀ n, N ≤ n → ofLex f.1 n = MooreZeta.zero C}

/-- The levels of `η_C` increase. -/
theorem etaLevel_mono : Monotone (etaLevel C) :=
  fun _ _ hNM _ hf n hn ↦ hf n (hNM.trans hn)

/-- The levels exhaust `η_C`. -/
theorem iUnion_etaLevel : ⋃ N, etaLevel C N = Set.univ :=
  Set.eq_univ_of_forall fun f ↦ Set.mem_iUnion.mpr f.2

/-- Restriction of a level-`N` sequence to its first `N` coordinates. -/
def etaLevelRestrict (N : ℕ) (x : etaLevel C N) : Lex (Fin N → MooreZeta C) :=
  toLex fun i ↦ ofLex x.1.1 i

/-- Every finite sequence in `ζ_C^N` extends by zeros to an element of the `N`-th level. -/
theorem etaLevelRestrict_surjective (N : ℕ) : Function.Surjective (etaLevelRestrict C N) := by
  intro g
  let f : Lex (ℕ → MooreZeta C) :=
    toLex fun n ↦ if h : n < N then ofLex g ⟨n, h⟩ else MooreZeta.zero C
  have hf : ∀ n, N ≤ n → ofLex f n = MooreZeta.zero C := fun n hn ↦ by
    simp [f, show ¬ n < N by omega]
  refine ⟨⟨⟨f, N, hf⟩, hf⟩, ?_⟩
  apply toLex.symm.injective
  funext i
  simp [etaLevelRestrict, f]

/-- Restriction to the first `N` coordinates is strictly monotone on the `N`-th level: two
sequences of the level first differ below `N`. -/
theorem etaLevelRestrict_strictMono [LinearOrder C] (N : ℕ) :
    StrictMono (etaLevelRestrict C N) := by
  intro x y hxy
  obtain ⟨i, hlt, hi⟩ := MooreEta.lt_iff.mp (show x.1 < y.1 from hxy)
  have hiN : i < N := by
    by_contra h
    push Not at h
    rw [x.2 i h, y.2 i h] at hi
    exact lt_irrefl _ hi
  exact ⟨⟨i, hiN⟩, fun j hj ↦ hlt j hj, hi⟩

/-- The order isomorphism between the `N`-th level of `η_C` and `ζ_C^N`. -/
noncomputable def etaLevelOrderIso [LinearOrder C] (N : ℕ) :
    etaLevel C N ≃o Lex (Fin N → MooreZeta C) :=
  (etaLevelRestrict_strictMono C N).orderIsoOfSurjective _ (etaLevelRestrict_surjective C N)

/-- The abstract of Moore 2009: `η_C` is the direct limit of the finite lexicographic powers
`ζ_C^N`. The `N`-th level of `η_C` is isomorphic to `ζ_C^N` (lexicographic order), and the
isomorphisms can be chosen compatibly with the inclusions `etaLevel C N ⊆ etaLevel C (N + 1)`
and the canonical embeddings `ζ_C^N → ζ_C^{N+1}` appending `0`. -/
theorem exists_etaLevel_orderIso [LinearOrder C] :
    ∃ e : (N : ℕ) → (etaLevel C N ≃o Lex (Fin N → MooreZeta C)),
      ∀ N (x : etaLevel C N),
        ofLex (e (N + 1) ⟨x.1, etaLevel_mono C (Nat.le_succ N) x.2⟩) =
          Fin.snoc (α := fun _ ↦ MooreZeta C) (ofLex (e N x)) (MooreZeta.zero C) := by
  refine ⟨etaLevelOrderIso C, fun N x ↦ ?_⟩
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]
    exact x.2 N le_rfl
  · simp only [Fin.snoc_castSucc]
    rfl

end Eta

/-! ### Definition 4.1 and the remarks after it -/

section Subtrees

variable {β : Type}

/-- **Definition 4.1** (Moore 2009): a family `F` of subtrees of `T` is **predense** if every
subtree `U` of `T` has uncountable intersection with some `V ∈ F`. -/
def IsPredense (T : Set (Node.{u} β)) (F : Set (Set (Node.{u} β))) : Prop :=
  ∀ U, IsSubtree T U → ∃ V ∈ F, ¬ (U ∩ V).Countable

/-- Definition 4.1, parenthetical remark: if `U`, `V` are subtrees with `U ∩ V` uncountable, then
`U ∩ V` is a subtree. -/
theorem isSubtree_inter {T U V : Set (Node.{u} β)} (hU : IsSubtree T U) (hV : IsSubtree T V)
    (h : ¬ (U ∩ V).Countable) : IsSubtree T (U ∩ V) :=
  ⟨Set.inter_subset_left.trans hU.1, hU.2.1.inter hV.2.1, h⟩

/-- Moore 2009, after Definition 4.1: `F ∪ F^⊥` is predense. -/
theorem isPredense_union_perp (T : Set (Node.{u} β)) (F : Set (Set (Node.{u} β))) :
    IsPredense T (F ∪ perp T F) := by
  intro U hU
  by_cases h : ∃ V ∈ F, ¬ (U ∩ V).Countable
  · obtain ⟨V, hV, hUV⟩ := h
    exact ⟨V, Or.inl hV, hUV⟩
  · push Not at h
    exact ⟨U, Or.inr ⟨hU, h⟩, by rw [Set.inter_self]; exact hU.2.2⟩

/-- Moore 2009, after Definition 4.1: `(F^⊥)^⊥` contains `F`, for a family `F` of subtrees. -/
theorem subset_perp_perp (T : Set (Node.{u} β)) {F : Set (Set (Node.{u} β))}
    (hF : ∀ U ∈ F, IsSubtree T U) : F ⊆ perp T (perp T F) := by
  intro U hU
  refine ⟨hF U hU, fun V hV ↦ ?_⟩
  rw [Set.inter_comm]
  exact hV.2 U hU

end Subtrees

end Moore2009
