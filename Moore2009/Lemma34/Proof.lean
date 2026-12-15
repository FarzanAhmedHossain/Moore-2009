/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.Lemma34.StandardForm
public import Moore2009.Lemma34.FastFor

/-!
# Moore 2009, proofs of Lemma 3.4 and of the c.c.c. of `Q`

* `lemma_3_4_of_hypH`: **Lemma 3.4**. After a Δ-system reduction (the MR package's
  `exists_deltaSystem`: the root part of the conditions is common, and the new parts form a
  disjoint sequence), the new parts are refined to standard form
  (`exists_isStandardForm_of_respects`), then (H) is applied once per coordinate and the
  coordinates are made co-monotone using a chain of `C²` (Moore uses `C^{2n}` once; one coordinate
  at a time suffices). Moore's two cases then show that `q_ξ ∪ q_η` is order preserving.
* `hasCCC_of_isFastEnough'`: the claim after Definition 3.5. An uncountable antichain of `Q` is
  refined to a Δ-system; Lemma 3.4 makes the unions order preserving on an uncountable set of
  indices and fast enoughness (applied to the new parts) gives two of them whose union respects
  `E`.
-/

@[expose] public section

universe u

namespace Moore2009

open Set Order
open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

variable {A C : Type u} [LinearOrder A] [LinearOrder C]

/-- **(H), one coordinate**: if `x` is injective on an uncountable `S`, then on an uncountable
`S' ⊆ S` the order of the points `x ν` is that of labels `ℓ ν` in `C` (points of a copy of `C`
inside `x '' S`). -/
theorem exists_label (hC : IsCountryman C) (hH : HypH A C) {S : Set Omega1.{u}}
    (hS : ¬ S.Countable) (x : Omega1.{u} → A) (hx : InjOn x S) :
    ∃ S' ⊆ S, ¬ S'.Countable ∧ ∃ ℓ : Omega1.{u} → C, InjOn ℓ S' ∧
      ∀ ν ∈ S', ∀ ν' ∈ S', (x ν < x ν' ↔ ℓ ν < ℓ ν') := by
  classical
  have hX : ¬ (x '' S).Countable := fun h ↦
    hS (MapsTo.countable_of_injOn (mapsTo_image x S) hx h)
  obtain ⟨e⟩ := hH _ hX
  set e' : C ↪o A := e.trans (OrderEmbedding.subtype _) with he'
  set Sx := {ξ | ξ ∈ S ∧ x ξ ∈ range e'} with hSx
  have hSxc : ¬ Sx.Countable := by
    intro h
    have hr : (range e').Countable := (h.image x).mono (by
      rintro _ ⟨c, rfl⟩
      obtain ⟨ξ, hξ, hξc⟩ := (e c).2
      exact ⟨ξ, ⟨hξ, c, hξc.symm⟩, hξc⟩)
    have := hC.1
    exact not_countable_univ (α := C) (MapsTo.countable_of_injOn (mapsTo_range e' univ)
      e'.injective.injOn hr)
  have hpre : ∀ ν, ∃ c : C, ν ∈ Sx → e' c = x ν := fun ν ↦ by
    by_cases hν : ν ∈ Sx
    · obtain ⟨c, hc⟩ := hν.2
      exact ⟨c, fun _ ↦ hc⟩
    · have := hC.1
      exact ⟨Classical.arbitrary C, fun h ↦ absurd h hν⟩
  choose ℓ hℓ using hpre
  refine ⟨Sx, fun ν hν ↦ hν.1, hSxc, ℓ, fun ν hν ν' hν' h ↦ ?_, fun ν hν ν' hν' ↦ ?_⟩
  · exact hx hν.1 hν'.1 (by rw [← hℓ ν hν, ← hℓ ν' hν', h])
  · rw [← hℓ ν hν, ← hℓ ν' hν']
    exact e'.lt_iff_lt

/-- **Co-monotone coordinates** (the use of (H) and of chains of `C²` in the proof of
Lemma 3.4): if `x` (in `A`) and `y` (in `C`) are injective on an uncountable `S`, then on an
uncountable `S' ⊆ S` we have `x ν < x ν' ↔ y ν < y ν'`. -/
theorem exists_comonotone (hC : IsCountryman C) (hH : HypH A C) {S : Set Omega1.{u}}
    (hS : ¬ S.Countable) (x : Omega1.{u} → A) (y : Omega1.{u} → C) (hx : InjOn x S)
    (hy : InjOn y S) :
    ∃ S' ⊆ S, ¬ S'.Countable ∧ ∀ ν ∈ S', ∀ ν' ∈ S', (x ν < x ν' ↔ y ν < y ν') := by
  obtain ⟨S1, hS1, hS1c, ℓ, hℓ, hxℓ⟩ := exists_label hC hH hS x hx
  obtain ⟨-, K, hKcov, hKch⟩ := hC
  choose mK hmK using hKcov
  obtain ⟨k, hk⟩ := exists_not_countable_fiber hS1c (fun ν ↦ mK (ℓ ν, y ν)) (Set.to_countable _)
  refine ⟨{ν | ν ∈ S1 ∧ mK (ℓ ν, y ν) = k}, fun ν hν ↦ hS1 hν.1, hk, fun ν hν ν' hν' ↦ ?_⟩
  rw [hxℓ ν hν.1 ν' hν'.1]
  by_cases hνν : ν = ν'
  · subst hνν
    exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  have hℓne : ℓ ν ≠ ℓ ν' := fun h ↦ hνν (hℓ hν.1 hν'.1 h)
  have hyne : y ν ≠ y ν' := fun h ↦ hνν (hy (hS1 hν.1) (hS1 hν'.1) h)
  have hp := hmK (ℓ ν, y ν)
  have hp' := hmK (ℓ ν', y ν')
  rw [show mK (ℓ ν, y ν) = k from hν.2] at hp
  rw [show mK (ℓ ν', y ν') = k from hν'.2] at hp'
  rcases hKch k hp hp' (fun h ↦ hℓne (congrArg Prod.fst h)) with h | h
  · exact iff_of_true (lt_of_le_of_ne h.1 hℓne) (lt_of_le_of_ne h.2 hyne)
  · exact iff_of_false (not_lt.mpr h.1) (not_lt.mpr h.2)

/-- **Moore's two cases** (proof of Lemma 3.4): for `ξ < η` in a sequence in standard form, if
`q_ξ` respects `ξ` and corresponding points are co-monotone, then every cross pair `(ξ_a, η_b)`
is ordered alike in `A` and in `C`. -/
theorem IsStandardForm.cross_order {ιA : A ≃ Omega1.{u}} {ιC : C ≃ Omega1.{u}}
    {q : Omega1.{u} → Finset (A × C)} {Γ : Set Omega1.{u}} {n : ℕ} {γ : Omega1.{u}}
    {pt : Omega1.{u} → Fin n → A × C} (hsf : IsStandardForm ιA ιC q Γ n γ pt)
    (hq : ∀ ξ, OrderCond (q ξ)) (hdisj : IsDisjointSeq q) {ξ η : Omega1.{u}} (hξ : ξ ∈ Γ)
    (hη : η ∈ Γ) (hξη : ξ < η) (hrξ : Respects ιA ιC (q ξ) ξ)
    (hcoh : ∀ b, ((pt ξ b).1 < (pt η b).1 ↔ (pt ξ b).2 < (pt η b).2)) (a b : Fin n) :
    (pt ξ a).1 < (pt η b).1 ↔ (pt ξ a).2 < (pt η b).2 := by
  by_cases hab : a = b
  · subst hab
    exact hcoh a
  have hxa := hsf.fst_ne hξ hab
  have hya := hsf.snd_ne hq hξ hab
  obtain ⟨hxb, hyb⟩ := hsf.ne_of_ne hdisj hξ hη hξη.ne b b
  obtain ⟨hxab, hyab⟩ := hsf.ne_of_ne hdisj hξ hη hξη.ne a b
  have hR2 := hrξ.2 _ (hsf.mem hξ a) _ (hsf.mem hξ b) hxa
  obtain ⟨⟨hlA, huA⟩, ⟨hlC, huC⟩⟩ := hsf.cross ξ hξ η hη hξη b
  by_cases hsmall : deltaA ιA (pt ξ a).1 (pt ξ b).1 < ξ
  · obtain ⟨h1, h2⟩ := hsf.inner ξ hξ a b hab hsmall
    have pA := lt_iff_of_deltaA_lt (ι := ιA) hxa.symm hxb
      (by rw [deltaA_symm]; exact h1.trans hlA)
    have pC := lt_iff_of_deltaA_lt (ι := ιC) hya.symm hyb
      (by rw [deltaA_symm]; exact h2.trans hlC)
    rw [lt_iff_not_gt_of_ne hxab, ← pA, ← lt_iff_not_gt_of_ne hxa,
      (hq ξ) _ (hsf.mem hξ a) _ (hsf.mem hξ b), lt_iff_not_gt_of_ne hya, pC,
      ← lt_iff_not_gt_of_ne hyab]
  · push Not at hsmall
    have hC1 : ξ ≤ deltaA ιC (pt ξ a).2 (pt ξ b).2 :=
      not_lt.mp fun h ↦ absurd (hR2.mpr h) (not_lt.mpr hsmall)
    have pA := lt_iff_of_deltaA_lt (ι := ιA) hxb hxa.symm
      (by rw [deltaA_symm (pt ξ b).1 (pt ξ a).1]; exact huA.trans_le hsmall)
    have pC := lt_iff_of_deltaA_lt (ι := ιC) hyb hya.symm
      (by rw [deltaA_symm (pt ξ b).2 (pt ξ a).2]; exact huC.trans_le hC1)
    rw [← pA, hcoh b, pC]

/-- **Lemma 3.4** (Moore 2009; (H)): if `⟨q_ξ : ξ < ω₁⟩` are elements of `Q₀` which all respect a
club `E`, then on an uncountable `Γ` all unions `q_ξ ∪ q_η` are order preserving. -/
theorem lemma_3_4_of_hypH (hA : Order.IsAronszajnLine A) (hC : IsCountryman C) (hH : HypH A C)
    (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u}) {E : Set Omega1.{u}} (hE : IsClub E)
    (q : Omega1.{u} → Finset (A × C)) (hq : ∀ ξ, OrderCond (q ξ))
    (hqE : ∀ ξ, ∀ ε ∈ E, Respects ιA ιC (q ξ) ε) :
    ∃ Γ : Set Omega1.{u}, ¬ Γ.Countable ∧ ∀ ξ ∈ Γ, ∀ η ∈ Γ, ξ ≠ η → OrderCond (q ξ ∪ q η) := by
  classical
  by_cases hfib : ∃ s, ¬ {ξ | q ξ = s}.Countable
  · obtain ⟨s, hs⟩ := hfib
    refine ⟨_, hs, fun ξ hξ η hη _ ↦ ?_⟩
    have h1 : q ξ = s := hξ
    have h2 : q η = s := hη
    rw [h1, h2, Finset.union_self, ← h1]
    exact hq ξ
  push Not at hfib
  let r : Omega1.{u} → RespCond ιA ιC E := fun ξ ↦ ⟨q ξ, hq ξ, hqE ξ⟩
  have h𝒜 : ¬ (range r).Countable := by
    intro hc
    refine not_countable_univ (α := Omega1.{u}) ((hc.biUnion fun a _ ↦ hfib a.graph).mono ?_)
    intro ξ _
    exact mem_biUnion (mem_range_self ξ) (show q ξ = (r ξ).graph from rfl)
  obtain ⟨qf, T, n0, hinj, hmem, hT, -, hDS⟩ := exists_deltaSystem hE.isCofinal h𝒜
  choose σ hσ using hmem
  have hσq : ∀ ν, q (σ ν) = (qf ν).graph := fun ν ↦ congrArg RespCond.graph (hσ ν)
  have hσinj : Function.Injective σ := fun ν ν' h ↦ hinj (by rw [← hσ ν, ← hσ ν', h])
  set q' : Omega1.{u} → Finset (A × C) := fun ν ↦ (qf ν).graph \ T with hq'def
  have hq' : ∀ ν, OrderCond (q' ν) := fun ν ↦ (qf ν).orderCond.mono Finset.sdiff_subset
  have hdisj' : IsDisjointSeq q' := fun ν ν' h p hp p' hp' ↦ hDS ν ν' h p hp p' hp'
  have hq'E : ∀ ν, ∀ ε ∈ E, Respects ιA ιC (q' ν) ε := fun ν ε hε ↦
    Respects.mono ((qf ν).respects ε hε) Finset.sdiff_subset
  obtain ⟨Γ0, n, γ, pt, hΓ0, hΓ0E, hsf⟩ :=
    exists_isStandardForm_of_respects hA hC hH ιA ιC q' hq' hdisj' hE hq'E
  have hinjA : ∀ i, InjOn (fun ν ↦ (pt ν i).1) Γ0 := fun i ν hν ν' hν' h ↦ by
    by_contra hne
    exact (hsf.ne_of_ne hdisj' hν hν' hne i i).1 h
  have hinjC : ∀ i, InjOn (fun ν ↦ (pt ν i).2) Γ0 := fun i ν hν ν' hν' h ↦ by
    by_contra hne
    exact (hsf.ne_of_ne hdisj' hν hν' hne i i).2 h
  obtain ⟨Γ1, hΓ1, hΓ1c, hcoh⟩ := exists_forall_of_hereditary
    (fun i S ↦ ∀ ν ∈ S, ∀ ν' ∈ S, ((pt ν i).1 < (pt ν' i).1 ↔ (pt ν i).2 < (pt ν' i).2)) hΓ0
    (fun i S S' hP hS' ν hν ν' hν' ↦ hP ν (hS' hν) ν' (hS' hν'))
    (fun i S hS hSc ↦ exists_comonotone hC hH hSc _ _ ((hinjA i).mono hS) ((hinjC i).mono hS))
  have hcross : ∀ ν ∈ Γ1, ∀ ν' ∈ Γ1, ν < ν' → ∀ p ∈ (qf ν).graph, ∀ p' ∈ (qf ν').graph,
      (p.1 < p'.1 ↔ p.2 < p'.2) := by
    intro ν hν ν' hν' hlt p hp p' hp'
    by_cases hpT : p ∈ T
    · exact (qf ν').orderCond p (hT ν' hpT) p' hp'
    by_cases hp'T : p' ∈ T
    · exact (qf ν).orderCond p hp p' (hT ν hp'T)
    obtain ⟨a, rfl⟩ := hsf.exists_eq (hΓ1 hν) (Finset.mem_sdiff.mpr ⟨hp, hpT⟩)
    obtain ⟨b, rfl⟩ := hsf.exists_eq (hΓ1 hν') (Finset.mem_sdiff.mpr ⟨hp', hp'T⟩)
    exact hsf.cross_order hq' hdisj' (hΓ1 hν) (hΓ1 hν') hlt (hq'E ν ν (hΓ0E (hΓ1 hν)))
      (fun b ↦ hcoh b ν hν ν' hν') a b
  have hunion : ∀ ν ∈ Γ1, ∀ ν' ∈ Γ1, ν < ν' → OrderCond ((qf ν).graph ∪ (qf ν').graph) := by
    intro ν hν ν' hν' hlt p hp p' hp'
    rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hp' with hp' | hp'
    · exact (qf ν).orderCond p hp p' hp'
    · exact hcross ν hν ν' hν' hlt p hp p' hp'
    · by_cases hpT : p ∈ T
      · exact (qf ν).orderCond p (hT ν hpT) p' hp'
      by_cases hp'T : p' ∈ T
      · exact (qf ν').orderCond p hp p' (hT ν' hp'T)
      obtain ⟨h1, h2⟩ := hDS ν ν' hlt.ne p' (Finset.mem_sdiff.mpr ⟨hp', hp'T⟩) p
        (Finset.mem_sdiff.mpr ⟨hp, hpT⟩)
      exact lt_iff_lt_swap h1 h2 (hcross ν hν ν' hν' hlt p' hp' p hp)
    · exact (qf ν').orderCond p hp p' hp'
  refine ⟨σ '' Γ1, fun hc ↦ hΓ1c (MapsTo.countable_of_injOn (mapsTo_image σ Γ1)
    hσinj.injOn hc), ?_⟩
  rintro _ ⟨ν, hν, rfl⟩ _ ⟨ν', hν', rfl⟩ hne
  rw [hσq, hσq]
  rcases lt_trichotomy ν ν' with h | h | h
  · exact hunion ν hν ν' hν' h
  · exact absurd (h ▸ rfl) hne
  · rw [Finset.union_comm]
    exact hunion ν' hν' ν hν h

/-- The claim after **Definition 3.5** (Moore 2009; (H)): for a club `E` fast enough for `A` and
`C`, the poset `Q` of conditions respecting `E` is c.c.c. -/
theorem hasCCC_of_isFastEnough' (hA : Order.IsAronszajnLine A) (hC : IsCountryman C)
    (hH : HypH A C) (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u}) {E : Set Omega1.{u}}
    (hE : IsClub E) (hfast : IsFastEnough ιA ιC E) :
    HasCountableChainCondition (RespCond ιA ιC E) := by
  classical
  refine ⟨fun 𝒜 h𝒜 ↦ ?_⟩
  by_contra hc
  have hpw := isForcingAntichain_iff.mp h𝒜
  obtain ⟨qf, T, n0, hinj, hmem, hT, -, hDS⟩ := exists_deltaSystem hE.isCofinal hc
  obtain ⟨Γ, hΓ, hΓO⟩ := lemma_3_4_of_hypH hA hC hH ιA ιC hE (fun ν ↦ (qf ν).graph)
    (fun ν ↦ (qf ν).orderCond) (fun ν ↦ (qf ν).respects)
  obtain ⟨g, hg, hgΓ⟩ := exists_injective_omega1 hΓ
  set q'' : Omega1.{u} → Finset (A × C) := fun ν ↦ (qf (g ν)).graph \ T with hq''
  obtain ⟨ν, ν', -, -, hne, hresp⟩ := hfast q''
    (fun ν ↦ (qf (g ν)).orderCond.mono Finset.sdiff_subset)
    (fun ν ν' h p hp p' hp' ↦ hDS (g ν) (g ν') (hg.ne h) p hp p' hp')
    (fun ν ε hε ↦ Respects.mono ((qf (g ν)).respects ε hε) Finset.sdiff_subset) ⊥
  set ξ := g ν
  set η := g ν'
  have hξη : ξ ≠ η := hg.ne hne
  have hR : ∀ ε ∈ E, Respects ιA ιC ((qf ξ).graph ∪ (qf η).graph) ε := by
    intro ε hε
    -- a point of the union lies in the root, or in the new part of its condition
    have hloc : ∀ p ∈ (qf ξ).graph ∪ (qf η).graph,
        (p ∈ (qf ξ).graph ∧ p ∈ (qf η).graph) ∨ p ∈ q'' ν ∪ q'' ν' := by
      intro p hp
      by_cases hpT : p ∈ T
      · exact Or.inl ⟨hT ξ hpT, hT η hpT⟩
      · rcases Finset.mem_union.mp hp with hp | hp
        · exact Or.inr (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, hpT⟩))
        · exact Or.inr (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, hpT⟩))
    refine ⟨fun p hp ↦ ?_, fun p hp p' hp' hne' ↦ ?_⟩
    · rcases Finset.mem_union.mp hp with hp | hp
      · exact ((qf ξ).respects ε hε).1 p hp
      · exact ((qf η).respects ε hε).1 p hp
    · rcases hloc p hp with ⟨h1, h2⟩ | h1
      · rcases Finset.mem_union.mp hp' with hp' | hp'
        · exact ((qf ξ).respects ε hε).2 p h1 p' hp' hne'
        · exact ((qf η).respects ε hε).2 p h2 p' hp' hne'
      · rcases hloc p' hp' with ⟨h3, h4⟩ | h3
        · rcases Finset.mem_union.mp hp with hp | hp
          · exact ((qf ξ).respects ε hε).2 p hp p' h3 hne'
          · exact ((qf η).respects ε hε).2 p hp p' h4 hne'
        · exact (hresp ε hε).2 p h1 p' h3 hne'
  let r : RespCond ιA ιC E :=
    ⟨(qf ξ).graph ∪ (qf η).graph, hΓO ξ (hgΓ ν) η (hgΓ ν') hξη, hR⟩
  exact incompatible_iff.mp (hpw (hmem ξ) (hmem η) (hinj.ne hξη))
    (compatible_iff.mpr ⟨r, RespCond.le_iff.mpr Finset.subset_union_left,
      RespCond.le_iff.mpr Finset.subset_union_right⟩)

end Moore2009
