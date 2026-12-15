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
  `MA(𝔠)` is refutable; so `ℵ₁` is the only nontrivial value of the cardinal in both axioms.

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

end UniversalAronszajn.NonVacuity
