/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Bridge
public import Solution
import Moore2009.ClubIso.Std
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.ALineBasic
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Embedding
import PaperLib.SetTheory.IteratedProperForcing.ProperForcingAxiom

/-!
# Non-vacuity checks and calibration of the hypotheses

Untrusted, and not part of the comparator check. Using the two-way bridges of `Bridge.lean`, this
module shows, for the `ChallengeDeps` definitions that `Challenge.lean` states its theorems with:

* normal Aronszajn trees exist, so the hypothesis `StdClubIsoHyp` ("any two normal Aronszajn
  trees are club isomorphic") quantifies over a nonempty class and
  `normal_aronszajn_trees_clubIso_of_PFA` is not vacuous;
* there is an Aronszajn line that is not Countryman (`C + C*` for a Countryman line `C`), so the
  hypotheses of `non_countryman_contains_countryman_and_reverse` are satisfiable;
* `PFA(ℵ₀)` holds in ZFC, while `PFA(ℵ₂)` and `PFA(𝔠)` are refutable, and `MA(ℵ₀)` holds while
  `MA(𝔠)` is refutable; so `ℵ₁` is the only nontrivial value of the cardinal in both axioms;
* partial checks on the predicates negated by `no_kurepa_tree_of_PFA` and
  `countryman_no_souslin_suborder`: the `ω₁`-tree and countable-levels clauses of
  `IsKurepaTree` hold together (for any Aronszajn tree), and each of the two topological clauses
  of `HasSouslinSuborder` (ccc, not separable) holds for some suborder with its own order
  topology (`Set.univ ⊆ ℝ`, respectively `Set.univ ⊆ ℝ ×ₗ ℤ`). That the predicates themselves
  are satisfiable is independent of ZFC.

The satisfiability of the line hypotheses of Theorem 1.1 is a theorem of the Challenge itself
(`exists_aleph1Dense_nonStationary_countryman`). The consistency of `PFA` and of `StdClubIsoHyp`
(which follows from `PFA`) is not provable in Lean.
-/

@[expose] public section

universe u

namespace UniversalAronszajn.NonVacuity

open UniversalAronszajn.Bridge

/-- Normal Aronszajn trees exist, so `StdClubIsoHyp` is not vacuous. -/
theorem exists_normal_aronszajn_tree :
    ∃ (T : Type u) (_ : PartialOrder T), IsAronszajnTree T ∧ IsNormalTree T := by
  obtain ⟨T, _, hA, hN⟩ := Moore2009.exists_aronszajn_normalInf.{u}
  exact ⟨T, inferInstance, hA, isNormalTree_iff.2 hN.1⟩

/-- There is an Aronszajn line that is not Countryman (`C + C*` for a Countryman line `C`). -/
theorem exists_aronszajn_not_countryman :
    ∃ (A : Type u) (_ : LinearOrder A), IsAronszajnLine A ∧ ¬ IsCountryman A := by
  obtain ⟨C, _, hC⟩ := Papers.martinez_ranero_wqo_aronszajn_lines_2011.exists_isCountryman.{u}
  have hC' : IsCountryman C := hC
  have hCu : Uncountable C := hC.1
  have hinl := Papers.martinez_ranero_wqo_aronszajn_lines_2011.inlEmb C Cᵒᵈ
  refine ⟨C ⊕ₗ Cᵒᵈ, inferInstance, ?_, fun hD ↦ ?_⟩
  · rcases Papers.martinez_ranero_wqo_aronszajn_lines_2011.isAronszajnLine_or_countable_sumLex
      (Or.inl hC.isAronszajnLine) (Or.inl hC.orderDual.isAronszajnLine) with h | h
    · exact h
    · exact absurd (Countable.of_equiv _ (Equiv.ofInjective _ hinl.injective).symm)
        not_countable
  · have hD' : Papers.martinez_ranero_wqo_aronszajn_lines_2011.IsCountryman (C ⊕ₗ Cᵒᵈ) := hD
    have hr := (Papers.martinez_ranero_wqo_aronszajn_lines_2011.emb_sum_right
      (α := C) (β := Cᵒᵈ)).some.dual
    exact not_countable (hD'.countable_of_orderEmbedding_of_orderEmbedding_orderDual hinl
      ((OrderIso.dualDual C).toOrderEmbedding.trans hr))

/-- `PFA(ℵ₀)` holds, while `PFA(ℵ₂)` and `PFA(𝔠)` fail, for the `ChallengeDeps` definitions. -/
theorem properForcingAxiomAt_calibration :
    UniversalAronszajn.ProperForcingAxiomAt (Cardinal.aleph0 : Cardinal.{u}) ∧
      ¬ UniversalAronszajn.ProperForcingAxiomAt (Cardinal.aleph 2 : Cardinal.{u}) ∧
      ¬ UniversalAronszajn.ProperForcingAxiomAt (Cardinal.continuum : Cardinal.{u}) :=
  ⟨(properForcingAxiomAt_iff _).2 Forcing.properForcingAxiomAt_aleph0,
    fun h ↦ Forcing.not_properForcingAxiomAt_aleph_two ((properForcingAxiomAt_iff _).1 h),
    fun h ↦ Forcing.not_properForcingAxiomAt_continuum ((properForcingAxiomAt_iff _).1 h)⟩

/-- `MA(ℵ₀)` holds and `MA(𝔠)` fails, for the `ChallengeDeps` definitions. -/
theorem martinsAxiom_calibration :
    UniversalAronszajn.MartinsAxiom (Cardinal.aleph0 : Cardinal.{u}) ∧
      ¬ UniversalAronszajn.MartinsAxiom (Cardinal.continuum : Cardinal.{u}) :=
  ⟨(martinsAxiom_iff _).2 Cardinal.martinsAxiom_aleph0,
    fun h ↦ Cardinal.not_martinsAxiom_continuum ((martinsAxiom_iff _).1 h)⟩

/-! ### Partial checks on the negated predicates

`no_kurepa_tree_of_PFA` and `countryman_no_souslin_suborder` conclude `¬ IsKurepaTree T` and
`¬ HasSouslinSuborder C`. Whether these predicates are satisfiable at all is independent of ZFC
(Kurepa trees exist in `L`; Souslin lines exist under `◇`), so it cannot be shown here. The
following checks only rule out that a single clause of either definition is unsatisfiable by
itself. -/

/-- The `ω₁`-tree and countable-levels clauses of `IsKurepaTree` are jointly satisfiable (by any
Aronszajn tree). The remaining clause, `ℵ₂` cofinal branches, is what `PFA` refutes. -/
theorem exists_omega1Tree_countable_levels :
    ∃ (T : Type u) (_ : PartialOrder T) (h : IsOmega1Tree T),
      ∀ α < (Cardinal.aleph 1).ord,
        Cardinal.mk (treeLevel h.isSetTheoreticTree α) ≤ Cardinal.aleph0 := by
  obtain ⟨T, _, hA, -⟩ := exists_normal_aronszajn_tree.{u}
  exact ⟨T, inferInstance, hA.1, fun α hα ↦ Cardinal.lt_aleph_one_iff.1 (hA.1.2.2.1 α hα)⟩

/-- The ccc clause of `HasSouslinSuborder` is satisfiable: `Set.univ ⊆ ℝ`, with the order
topology of its induced order, has the Suslin property. -/
theorem hasSuslinProperty_univ_real :
    @HasSuslinProperty (Set.univ : Set ℝ) (Preorder.topology _) := by
  let _ : TopologicalSpace (Set.univ : Set ℝ) := Preorder.topology _
  have _ : OrderTopology (Set.univ : Set ℝ) := ⟨rfl⟩
  exact (Homeomorph.hasSuslinProperty_iff (OrderIso.Set.univ (α := ℝ)).toHomeomorph).2
    (TopologicalSpace.HasSuslinProperty.of_secondCountableTopology ℝ)

/-- In `ℝ ×ₗ ℤ`, the open interval from `(x, n - 1)` to `(x, n + 1)` is `{(x, n)}`. -/
theorem lex_real_int_mem_Ioo_iff (x : ℝ) (n : ℤ) (z : ℝ ×ₗ ℤ) :
    (toLex (x, n - 1) < z ∧ z < toLex (x, n + 1)) ↔ z = toLex (x, n) := by
  obtain ⟨y, m⟩ := z
  change toLex (x, n - 1) < toLex (y, m) ∧ toLex (y, m) < toLex (x, n + 1) ↔
    toLex (y, m) = toLex (x, n)
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [Prod.Lex.toLex_lt_toLex] at h₁ h₂
    rcases h₁ with h₁ | ⟨rfl, h₁⟩
    · rcases h₂ with h₂ | ⟨h₂, -⟩
      · exact absurd (h₁.trans h₂) (lt_irrefl _)
      · exact absurd (h₂ ▸ h₁) (lt_irrefl _)
    · rcases h₂ with h₂ | ⟨-, h₂⟩
      · exact absurd h₂ (lt_irrefl _)
      · rw [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
        exact ⟨rfl, by omega⟩
  · rintro h
    rw [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Prod.Lex.toLex_lt_toLex, lt_irrefl, true_and, false_or]
    omega

/-- The non-separability clause of `HasSouslinSuborder` is satisfiable: `Set.univ ⊆ ℝ ×ₗ ℤ`,
with the order topology of its induced order, is discrete and uncountable, hence not
separable. -/
theorem not_separableSpace_univ_lex_real_int :
    ¬ @TopologicalSpace.SeparableSpace (Set.univ : Set (ℝ ×ₗ ℤ)) (Preorder.topology _) := by
  let _ : TopologicalSpace (Set.univ : Set (ℝ ×ₗ ℤ)) := Preorder.topology _
  have _ : OrderTopology (Set.univ : Set (ℝ ×ₗ ℤ)) := ⟨rfl⟩
  have _ : DiscreteTopology (Set.univ : Set (ℝ ×ₗ ℤ)) := by
    refine discreteTopology_iff_isOpen_singleton.2 fun p ↦ ?_
    have hIoo : ({p} : Set (Set.univ : Set (ℝ ×ₗ ℤ))) =
        Set.Ioo ⟨toLex ((ofLex p.1).1, (ofLex p.1).2 - 1), trivial⟩
          ⟨toLex ((ofLex p.1).1, (ofLex p.1).2 + 1), trivial⟩ := by
      ext q
      rw [Set.mem_singleton_iff, Set.mem_Ioo, ← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe,
        Subtype.ext_iff, lex_real_int_mem_Ioo_iff, Prod.mk.eta, toLex_ofLex]
    rw [hIoo]
    exact isOpen_Ioo
  rintro ⟨D, hDc, hDd⟩
  rw [dense_discrete] at hDd
  subst hDd
  have _ := Set.countable_univ_iff.1 hDc
  have : Countable (ℝ ×ₗ ℤ) := Countable.of_equiv _ (Equiv.Set.univ (ℝ ×ₗ ℤ))
  exact not_countable (α := ℝ)
    (Function.Injective.countable (f := fun x : ℝ ↦ toLex (x, (0 : ℤ)))
      fun a b h ↦ by simpa using h)

end UniversalAronszajn.NonVacuity
