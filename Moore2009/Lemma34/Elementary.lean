/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.Lemma34.Defs
public import Mathlib.ModelTheory.Skolem
public import Mathlib.ModelTheory.Encoding

/-!
# Moore 2009, Definition 3.5: the elementary ordinals contain a club

`exists_club_isElementaryOrdinal'`: for every `ν` in a club, the Skolem hull in `H(ω₂)` of the
codes of the ordinals below `ν` together with the codes of `A` and `C` is a countable elementary
submodel `N` with `N ∩ ω₁ = ν`. The Skolem hulls are closures under Mathlib's Skolem functions
(`FirstOrder.Language.skolem₁`), whose `setLang`-reducts are elementary
(`Substructure.elementarySkolem₁Reduct`). The hull of `ν` is the directed union of the hulls of
the initial segments `[0, μ]`, `μ < ν`, each of which meets `ω₁` in a bounded set; the club is the
set of closure points of the bound.
-/

@[expose] public section

universe u

namespace Moore2009

open FirstOrder FirstOrder.Language Set
open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

/-- The ordinal codes lie in `H(ω₂)`. -/
theorem ordCode_mem (α : Omega1.{u}) : ordCode α ∈ ZFSet.hereditarilyLt (Cardinal.aleph 2) := by
  rw [ordCode, ZFSet.mem_hereditarilyLt_iff, ZFSet.transitiveClosure_toZFSet,
    Ordinal.card_toZFSet]
  have h1 : (Ordinal.ToType.toOrd α : Ordinal.{u}).card < Cardinal.aleph 1 :=
    Cardinal.lt_ord.mp (Ordinal.ToType.toOrd α).2
  exact h1.trans (Cardinal.aleph_lt_aleph.mpr (by norm_num))

/-- The order codes lie in `H(ω₂)`. -/
theorem orderCode_mem {L : Type u} [LinearOrder L] (ι : L ≃ Omega1.{u}) :
    orderCode ι ∈ ZFSet.hereditarilyLt (Cardinal.aleph 2) := by
  have hW : (Ordinal.toZFSet (Cardinal.aleph.{u} 1).ord) ∈
      ZFSet.hereditarilyLt (Cardinal.aleph 2) := by
    rw [ZFSet.mem_hereditarilyLt_iff, ZFSet.transitiveClosure_toZFSet, Ordinal.card_toZFSet,
      Cardinal.card_ord]
    exact Cardinal.aleph_lt_aleph.mpr (by norm_num)
  have h0 : Cardinal.aleph0 ≤ Cardinal.aleph.{u} 2 := Cardinal.aleph0_le_aleph 2
  refine ZFSet.mem_hereditarilyLt_of_subset ?_ (ZFSet.prod_mem_hereditarilyLt h0 hW hW)
  intro z hz
  rw [orderCode, ZFSet.mem_pairSep] at hz
  obtain ⟨a, ha, b, hb, rfl, -⟩ := hz
  exact ZFSet.mem_prod.mpr ⟨a, ha, b, hb, rfl⟩

instance : Nonempty HOmega2.{u} :=
  ⟨⟨∅, ZFSet.empty_mem_hereditarilyLt (Cardinal.aleph0_le_aleph 2)⟩⟩

instance : Countable setLang.Symbols := by
  have : ∀ l, Countable (setLang.Functions l) := fun l ↦ by
    change Countable Empty
    infer_instance
  have : ∀ l, Countable (setLang.Relations l) := fun l ↦ by
    change Countable (PLift (l = 2))
    infer_instance
  change Countable ((Σ l, setLang.Functions l) ⊕ (Σ l, setLang.Relations l))
  infer_instance

instance : Countable (Σ l, (setLang.sum setLang.skolem₁).Functions l) := by
  have : ∀ n, Countable (setLang.BoundedFormula Empty n) := fun n ↦
    Function.Injective.countable (f := fun φ ↦ (⟨n, φ⟩ : Σ n, setLang.BoundedFormula Empty n))
      sigma_mk_injective
  have : ∀ l, Countable ((setLang.sum setLang.skolem₁).Functions l) := fun l ↦ by
    change Countable (Empty ⊕ setLang.BoundedFormula Empty (l + 1))
    infer_instance
  infer_instance

/-- Skolem hulls of countable sets are countable. -/
theorem countable_closure_skolem {s : Set HOmega2.{u}} (hs : s.Countable) :
    ((Substructure.closure (setLang.sum setLang.skolem₁) s : Set HOmega2.{u})).Countable := by
  have := hs.to_subtype
  rw [Substructure.coe_closure_eq_range_term_realize]
  exact countable_range _

theorem ordCode_injective : Function.Injective (ordCode : Omega1.{u} → ZFSet.{u}) := by
  intro α β h
  have h1 := Ordinal.toZFSet_injective h
  exact (Ordinal.ToType.mk.symm.injective (Subtype.ext h1))

/-- The elementary ordinals for `A` and `C` contain a club. -/
theorem exists_club_isElementaryOrdinal' {A C : Type u} [LinearOrder A] [LinearOrder C]
    (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u}) :
    ∃ E : Set Omega1.{u}, IsClub E ∧ ∀ ν ∈ E, IsElementaryOrdinal ιA ιC ν := by
  classical
  let cM : Omega1.{u} → HOmega2.{u} := fun α ↦ ⟨ordCode α, ordCode_mem α⟩
  have hcM : Function.Injective cM := fun α β h ↦ ordCode_injective (congrArg Subtype.val h)
  let a : HOmega2.{u} := ⟨orderCode ιA, orderCode_mem ιA⟩
  let c : HOmega2.{u} := ⟨orderCode ιC, orderCode_mem ιC⟩
  let P : Set HOmega2.{u} := {a, c}
  let H : Set Omega1.{u} → (setLang.sum setLang.skolem₁).Substructure HOmega2.{u} :=
    fun I ↦ Substructure.closure _ (cM '' I ∪ P)
  have hHc : ∀ I : Set Omega1.{u}, I.Countable → (H I : Set HOmega2.{u}).Countable :=
    fun I hI ↦ countable_closure_skolem ((hI.image cM).union ((countable_singleton c).insert a))
  have hS : ∀ μ : Omega1.{u}, (cM ⁻¹' (H (Iic μ) : Set HOmega2.{u})).Countable := fun μ ↦
    (hHc _ (Omega1.countable_Iic μ)).preimage hcM
  choose δ hδ using fun μ ↦ Omega1.exists_gt_of_countable (hS μ)
  refine ⟨closurePoints {δ}, isClub_closurePoints (countable_singleton δ), fun ν hν ↦ ?_⟩
  obtain ⟨hνmin, hνδ⟩ := hν
  have hδν : ∀ μ < ν, δ μ < ν := fun μ hμ ↦ hνδ δ rfl μ hμ
  let N := (H (Iio ν)).elementarySkolem₁Reduct
  have hmemN : ∀ x, x ∈ N ↔ x ∈ H (Iio ν) := fun x ↦ Iff.rfl
  refine ⟨N, ?_, ⟨a, ?_, rfl⟩, ⟨c, ?_, rfl⟩, fun α ↦ ⟨fun hα ↦ ⟨cM α, ?_, rfl⟩, ?_⟩⟩
  · exact (hHc _ (Omega1.countable_Iio ν)).to_subtype
  · exact (hmemN a).mpr (Substructure.subset_closure (Or.inr (Or.inl rfl)))
  · exact (hmemN c).mpr (Substructure.subset_closure (Or.inr (Or.inr rfl)))
  · exact (hmemN _).mpr (Substructure.subset_closure (Or.inl ⟨α, hα, rfl⟩))
  · rintro ⟨x, hx, hxα⟩
    have hxe : x = cM α := Subtype.ext hxα
    subst hxe
    obtain ⟨μ0, hμ0⟩ : ∃ μ, μ < ν := not_isMin_iff.mp hνmin
    have hU : cM '' Iio ν ∪ P = ⋃ μ : Iio ν, (cM '' Iic (μ : Omega1.{u}) ∪ P) := by
      ext y
      simp only [mem_union, mem_image, mem_iUnion]
      constructor
      · rintro (⟨β, hβ, rfl⟩ | hy)
        · exact ⟨⟨β, hβ⟩, Or.inl ⟨β, mem_Iic.mpr le_rfl, rfl⟩⟩
        · exact ⟨⟨μ0, hμ0⟩, Or.inr hy⟩
      · rintro ⟨μ, ⟨β, hβ, rfl⟩ | hy⟩
        · exact Or.inl ⟨β, (mem_Iic.mp hβ).trans_lt μ.2, rfl⟩
        · exact Or.inr hy
    have hxH : cM α ∈ H (Iio ν) := (hmemN _).mp hx
    have : Nonempty (Iio ν) := ⟨⟨μ0, hμ0⟩⟩
    have hdir : Directed (· ≤ ·) fun μ : Iio ν ↦ H (Iic (μ : Omega1.{u})) := by
      refine Monotone.directed_le fun μ μ' h ↦ Substructure.closure_mono ?_
      exact union_subset_union_left _ (image_mono (Iic_subset_Iic.mpr h))
    change cM α ∈ Substructure.closure _ (cM '' Iio ν ∪ P) at hxH
    rw [hU, Substructure.closure_iUnion, Substructure.mem_iSup_of_directed hdir] at hxH
    obtain ⟨μ, hμ⟩ := hxH
    exact (hδ μ α hμ).trans (hδν μ μ.2)

end Moore2009
