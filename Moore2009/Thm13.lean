/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Dichotomy.Main
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.CountrymanExistence

/-!
# Moore 2009, Theorem 1.3

J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131, Theorem 1.3:
under PFA, an Aronszajn line that is not Countryman contains copies of both `C` and `−C`, for some
(equivalently, any) Countryman line `C`.

* `Moore2009.theorem_1_3`: the "any" form.
* `Moore2009.theorem_1_3_some`: the "some" form.
* `Moore2009.theorem_1_3_iff`: the "equivalently" clause, for a fixed Aronszajn line `A`.

Moore's proof (§3) goes through the σ-closed-forcing route of Lemma 3.7. The MR package proves the
key step differently (`Univ.Dichotomy.equi_of_isEmpty_orderDual`: if `C* ⋠ A` then `A ≡ C`, from
`Univ.embedOfH` and `Univ.BasisN.basisN`); a non-Countryman `A` cannot embed into `C`, since
uncountable suborders of Countryman lines are Countryman (`IsCountryman.of_orderEmbedding`).
-/

public section

universe u

namespace Moore2009

open Papers.martinez_ranero_wqo_aronszajn_lines_2011 PaperLib.Order.Laver

/-- **Theorem 1.3** (Moore 2009; PFA), "any" form: if `A` is an Aronszajn line which is not
Countryman, then `A` contains isomorphic copies of both `C` and `−C` for every Countryman line
`C`. -/
theorem theorem_1_3 (hPFA : Forcing.ProperForcingAxiom.{u}) {A : Type u} [LinearOrder A]
    (hA : Order.IsAronszajnLine A) (hnot : ¬ IsCountryman A) {C : Type u} [LinearOrder C]
    (hC : IsCountryman C) : Nonempty (C ↪o A) ∧ Nonempty (Cᵒᵈ ↪o A) := by
  have hAu : Uncountable A := hA.uncountable
  -- if `D* ⋠ A` for a Countryman `D`, then `A ≡ D`, so `A ↪o D` and `A` would be Countryman
  have key : ∀ (D : Type u) [LinearOrder D], IsCountryman D → Nonempty (Dᵒᵈ ↪o A) := by
    intro D _ hD
    by_contra h
    have hE := Univ.Dichotomy.equi_of_isEmpty_orderDual hPFA hD hA (not_nonempty_iff.mp h)
    exact hnot (hD.of_orderEmbedding hE.1.some hAu)
  refine ⟨?_, key C hC⟩
  obtain ⟨f⟩ := key Cᵒᵈ hC.orderDual
  exact ⟨(OrderIso.dualDual C).toOrderEmbedding.trans f⟩

/-- **Theorem 1.3** (Moore 2009; PFA), "some" form: if `A` is an Aronszajn line which is not
Countryman, then for some Countryman line `C`, `A` contains copies of both `C` and `−C`. -/
theorem theorem_1_3_some (hPFA : Forcing.ProperForcingAxiom.{u}) {A : Type u} [LinearOrder A]
    (hA : Order.IsAronszajnLine A) (hnot : ¬ IsCountryman A) :
    ∃ (C : Type u) (_ : LinearOrder C), IsCountryman C ∧
      Nonempty (C ↪o A) ∧ Nonempty (Cᵒᵈ ↪o A) := by
  obtain ⟨C, _, hC⟩ := exists_isCountryman.{u}
  exact ⟨C, inferInstance, hC, theorem_1_3 hPFA hA hnot hC⟩

/-- The "(equivalently any)" clause of **Theorem 1.3** (Moore 2009; PFA): for an Aronszajn line
`A`, containing copies of both `C` and `−C` for some Countryman `C` is equivalent to containing
them for every Countryman `C`. -/
theorem theorem_1_3_iff (hPFA : Forcing.ProperForcingAxiom.{u}) {A : Type u} [LinearOrder A]
    (hA : Order.IsAronszajnLine A) :
    (∃ (C : Type u) (_ : LinearOrder C), IsCountryman C ∧
        Nonempty (C ↪o A) ∧ Nonempty (Cᵒᵈ ↪o A)) ↔
      ∀ (C : Type u) [LinearOrder C], IsCountryman C →
        Nonempty (C ↪o A) ∧ Nonempty (Cᵒᵈ ↪o A) := by
  refine ⟨fun ⟨D, _, hD, ⟨f⟩, ⟨g⟩⟩ C _ hC ↦ ?_, fun h ↦ ?_⟩
  · refine theorem_1_3 hPFA hA (fun hAC ↦ ?_) hC
    have hDc := hAC.countable_of_orderEmbedding_of_orderEmbedding_orderDual f
      ((OrderIso.dualDual D).toOrderEmbedding.trans g.dual)
    exact not_countable_iff.mpr hD.uncountable hDc
  · obtain ⟨C, _, hC⟩ := exists_isCountryman.{u}
    exact ⟨C, inferInstance, hC, h C hC⟩

end Moore2009
