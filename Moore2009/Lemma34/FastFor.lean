/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.Lemma34.Defs
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.CCC
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.EmbedOfH.Baumgartner

/-!
# Moore 2009, proof of Lemma 3.7: a club `E_q⃗` fast enough for one sequence in standard form

Moore remarks (proof of Lemma 3.7 / Remark 3.8) that every sequence `⟨q_ξ : ξ ∈ Γ⟩` of disjoint
elements of `Q₀` in standard form has a club `E_q⃗` which is fast enough for it. We prove the form
in which the remark is used: every club `E` with `E ∖ E_q⃗` countable is fast enough for the
sequence.

The proof:
* `exists_uniform_level`: for an uncountable `Γ'` and finitely many injective coordinates in two
  Aronszajn lines there is one level `N` such that above every `M` there are `ξ < η` in `Γ'` all of
  whose coordinates split below `N` (a uniform version of the MR package's `exists_pair_deltaA_lt`,
  from the same ultrafilter argument).
* For each `β`, restricting `Γ` to one `~_β`-class in every coordinate (pigeonhole) gives such an
  `N(β)` for pairs whose diagonal splitting levels also lie in `[β, N(β))`; `E_q⃗` is the club of
  nonzero closure points of `β ↦ N(β)`.
* `respects_cross`: if the diagonal pairs `(ξ_i, η_i)` respect `E` and split below some `ε₁ ∈ E`
  with `ε₁ < ξ`, then all cross pairs `(ξ_i, η_j)` respect `E` (items (2), (3) of standard form and
  the `Δ` calculus).
-/

@[expose] public section

universe u

namespace Moore2009

open Set Order
open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

variable {A C : Type u} [LinearOrder A] [LinearOrder C]

/-- A co-countable part of an uncountable set of countable ordinals is nonempty above every
bound. -/
theorem exists_mem_gt_of_not_countable {S : Set Omega1.{u}} (hS : ¬ S.Countable) (M : Omega1.{u}) :
    ¬ {ξ | ξ ∈ S ∧ M < ξ}.Countable := by
  intro h
  refine hS ((h.union (Omega1.countable_Iic M)).mono fun ξ hξ ↦ ?_)
  rcases le_or_gt ξ M with h' | h'
  · exact Or.inr h'
  · exact Or.inl ⟨hξ, h'⟩

/-- **Uniform level** (a uniform form of G2 L7): if `Γ'` is uncountable and the coordinates
`xs j`, `ys j` are injective on `Γ'`, there is a level `N` such that above every `M` there are
`ξ < η` in `Γ'` with all `2n` splitting levels below `N`. -/
theorem exists_uniform_level (hA : Order.IsAronszajnLine A) (hC : Order.IsAronszajnLine C)
    (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u}) {Γ' : Set Omega1.{u}} (hΓ' : ¬ Γ'.Countable)
    {n : ℕ} (xs : Fin n → Omega1.{u} → A) (ys : Fin n → Omega1.{u} → C)
    (hxs : ∀ j, InjOn (xs j) Γ') (hys : ∀ j, InjOn (ys j) Γ') :
    ∃ N : Omega1.{u}, ∀ M : Omega1.{u}, ∃ ξ ∈ Γ', ∃ η ∈ Γ', M < ξ ∧ ξ < η ∧ ∀ j,
      deltaA ιA (xs j ξ) (xs j η) < N ∧ deltaA ιC (ys j ξ) (ys j η) < N := by
  classical
  let F : Filter Omega1.{u} := Filter.comk (fun s ↦ (s ∩ Γ').Countable) (by simp)
    (fun t ht s hst ↦ ht.mono (inter_subset_inter_left Γ' hst))
    (fun s hs t ht ↦ by rw [union_inter_distrib_right]; exact hs.union ht)
  have hF : F.NeBot := by
    rw [Filter.neBot_iff]
    intro h
    have h0 : (∅ : Set Omega1.{u}) ∈ F := h ▸ Filter.mem_bot
    rw [Filter.mem_comk, compl_empty, univ_inter] at h0
    exact hΓ' h0
  let 𝒰 : Ultrafilter Omega1.{u} := Ultrafilter.of F
  have h𝒰F : (𝒰 : Filter Omega1.{u}) ≤ F := Ultrafilter.of_le F
  have h𝒰 : ∀ t ∈ 𝒰, ¬ (t ∩ Γ').Countable := by
    intro t ht hc
    have htc : tᶜ ∈ 𝒰 := h𝒰F (by rw [Filter.mem_comk, compl_compl]; exact hc)
    exact (Ultrafilter.compl_mem_iff_notMem.mp htc) ht
  have hmemF : ∀ M, {ξ | ξ ∈ Γ' ∧ M < ξ} ∈ 𝒰 := fun M ↦ h𝒰F (by
    rw [Filter.mem_comk]
    refine (Omega1.countable_Iic M).mono ?_
    rintro ξ ⟨hξ1, hξ2⟩
    exact not_lt.mp fun h ↦ hξ1 ⟨hξ2, h⟩)
  have hγA : ∀ j, ∃ γ, ∀ y : A, {ξ | G2.Sim ιA γ y (xs j ξ)} ∉ 𝒰 := fun j ↦
    G2.exists_level_no_large_class hA 𝒰 h𝒰 (hxs j)
  have hγC : ∀ j, ∃ γ, ∀ y : C, {ξ | G2.Sim ιC γ y (ys j ξ)} ∉ 𝒰 := fun j ↦
    G2.exists_level_no_large_class hC 𝒰 h𝒰 (hys j)
  choose γA hγA using hγA
  choose γC hγC using hγC
  set N : Omega1.{u} := Finset.univ.sup fun j ↦ max (γA j) (γC j) with hN
  have hle : ∀ j, max (γA j) (γC j) ≤ N := fun j ↦
    Finset.le_sup (f := fun j ↦ max (γA j) (γC j)) (Finset.mem_univ j)
  have hA' : ∀ j (y : A), {ξ | G2.Sim ιA N y (xs j ξ)} ∉ 𝒰 := fun j y h ↦
    hγA j y (Filter.mem_of_superset h fun _ hξ ↦
      G2.Sim.mono hξ ((le_max_left _ _).trans (hle j)))
  have hC' : ∀ j (y : C), {ξ | G2.Sim ιC N y (ys j ξ)} ∉ 𝒰 := fun j y h ↦
    hγC j y (Filter.mem_of_superset h fun _ hξ ↦
      G2.Sim.mono hξ ((le_max_right _ _).trans (hle j)))
  refine ⟨N, fun M ↦ ?_⟩
  obtain ⟨ξ, hξΓ, hξM⟩ := Ultrafilter.nonempty_of_mem (hmemF M)
  set U := {η | η ∈ Γ' ∧ ξ < η} ∩ ((⋂ j, {η | G2.Sim ιA N (xs j ξ) (xs j η)}ᶜ) ∩
    (⋂ j, {η | G2.Sim ιC N (ys j ξ) (ys j η)}ᶜ)) with hUdef
  have hU : U ∈ 𝒰 := Filter.inter_mem (hmemF ξ) (Filter.inter_mem
    (Filter.iInter_mem.mpr fun j ↦ Ultrafilter.compl_mem_iff_notMem.mpr (hA' j _))
    (Filter.iInter_mem.mpr fun j ↦ Ultrafilter.compl_mem_iff_notMem.mpr (hC' j _)))
  obtain ⟨η, ⟨hηΓ, hξη⟩, hηA, hηC⟩ := Ultrafilter.nonempty_of_mem hU
  rw [mem_iInter] at hηA hηC
  exact ⟨ξ, hξΓ, η, hηΓ, hξM, hξη, fun j ↦
    ⟨(G2.deltaA_lt_of_not_sim (hηA j)).2, (G2.deltaA_lt_of_not_sim (hηC j)).2⟩⟩

/-- **Bands**: in addition to `exists_uniform_level`, for a given `β` the pairs can be taken with
all splitting levels in `[β, N)` (restrict `Γ'` to one `~_β`-class in every coordinate). -/
theorem exists_band (hA : Order.IsAronszajnLine A) (hC : Order.IsAronszajnLine C)
    (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u}) {Γ' : Set Omega1.{u}} (hΓ' : ¬ Γ'.Countable)
    {n : ℕ} (xs : Fin n → Omega1.{u} → A) (ys : Fin n → Omega1.{u} → C)
    (hxs : ∀ j, InjOn (xs j) Γ') (hys : ∀ j, InjOn (ys j) Γ') (β : Omega1.{u}) :
    ∃ N : Omega1.{u}, ∀ M : Omega1.{u}, ∃ ξ ∈ Γ', ∃ η ∈ Γ', M < ξ ∧ ξ < η ∧ ∀ j,
      (β ≤ deltaA ιA (xs j ξ) (xs j η) ∧ deltaA ιA (xs j ξ) (xs j η) < N) ∧
      (β ≤ deltaA ιC (ys j ξ) (ys j η) ∧ deltaA ιC (ys j ξ) (ys j η) < N) := by
  have := countable_quotient_sim hA ιA β
  have := countable_quotient_sim hC ιC β
  let τ : Omega1.{u} → (Fin n → Quotient (simSetoid ιA β) × Quotient (simSetoid ιC β)) :=
    fun ξ j ↦ (Quotient.mk _ (xs j ξ), Quotient.mk _ (ys j ξ))
  obtain ⟨τ0, hfib⟩ := exists_not_countable_fiber hΓ' τ (Set.to_countable _)
  set Γβ := {ξ | ξ ∈ Γ' ∧ τ ξ = τ0} with hΓβ
  have hsub : Γβ ⊆ Γ' := fun ξ hξ ↦ hξ.1
  obtain ⟨N, hN⟩ := exists_uniform_level hA hC ιA ιC hfib xs ys
    (fun j ↦ (hxs j).mono hsub) (fun j ↦ (hys j).mono hsub)
  refine ⟨N, fun M ↦ ?_⟩
  obtain ⟨ξ, hξ, η, hη, hξM, hξη, hlt⟩ := hN M
  refine ⟨ξ, hξ.1, η, hη.1, hξM, hξη, fun j ↦ ⟨⟨?_, (hlt j).1⟩, ⟨?_, (hlt j).2⟩⟩⟩
  · have hτ := congrFun (hξ.2.trans hη.2.symm) j
    have hne : xs j ξ ≠ xs j η := fun h ↦ hξη.ne ((hxs j) hξ.1 hη.1 h)
    exact (le_deltaA_iff hne).mpr (Quotient.exact (congrArg Prod.fst hτ))
  · have hτ := congrFun (hξ.2.trans hη.2.symm) j
    have hne : ys j ξ ≠ ys j η := fun h ↦ hξη.ne ((hys j) hξ.1 hη.1 h)
    exact (le_deltaA_iff hne).mpr (Quotient.exact (congrArg Prod.snd hτ))

section StandardForm

variable {ιA : A ≃ Omega1.{u}} {ιC : C ≃ Omega1.{u}} {q : Omega1.{u} → Finset (A × C)}
  {Γ : Set Omega1.{u}} {n : ℕ} {γ : Omega1.{u}} {pt : Omega1.{u} → Fin n → A × C}

theorem IsStandardForm.mem (hsf : IsStandardForm ιA ιC q Γ n γ pt) {ξ : Omega1.{u}} (hξ : ξ ∈ Γ)
    (i : Fin n) : pt ξ i ∈ q ξ :=
  (hsf.enum ξ hξ).1 i

theorem IsStandardForm.exists_eq (hsf : IsStandardForm ιA ιC q Γ n γ pt) {ξ : Omega1.{u}}
    (hξ : ξ ∈ Γ) {p : A × C} (hp : p ∈ q ξ) : ∃ i, pt ξ i = p :=
  (hsf.enum ξ hξ).2.1 p hp

theorem IsStandardForm.fst_ne (hsf : IsStandardForm ιA ιC q Γ n γ pt) {ξ : Omega1.{u}}
    (hξ : ξ ∈ Γ) {i j : Fin n} (hij : i ≠ j) : (pt ξ i).1 ≠ (pt ξ j).1 :=
  (hsf.enum ξ hξ).2.2.injective.ne hij

theorem IsStandardForm.snd_ne (hsf : IsStandardForm ιA ιC q Γ n γ pt)
    (hq : ∀ ξ, OrderCond (q ξ)) {ξ : Omega1.{u}} (hξ : ξ ∈ Γ) {i j : Fin n} (hij : i ≠ j) :
    (pt ξ i).2 ≠ (pt ξ j).2 :=
  (hq ξ).snd_ne (hsf.mem hξ i) (hsf.mem hξ j) fun h ↦ hsf.fst_ne hξ hij (congrArg Prod.fst h)

theorem IsStandardForm.ne_of_ne (hsf : IsStandardForm ιA ιC q Γ n γ pt) (hdisj : IsDisjointSeq q)
    {ξ η : Omega1.{u}} (hξ : ξ ∈ Γ) (hη : η ∈ Γ) (hξη : ξ ≠ η) (i j : Fin n) :
    (pt ξ i).1 ≠ (pt η j).1 ∧ (pt ξ i).2 ≠ (pt η j).2 :=
  hdisj ξ η hξη _ (hsf.mem hξ i) _ (hsf.mem hη j)

/-- **Cross pairs** (proof of Lemma 3.7): let `ξ < η` be in `Γ`, let `q_ξ` respect `E`, and let
`ε₁ ∈ E` with `ε₁ < ξ` be above all the diagonal splitting levels `Δ(ξ_i, η_i)`, which are
`E`-equivalent on the two sides. Then every cross pair `(ξ_a, η_b)` is `E`-equivalent on the two
sides. -/
theorem IsStandardForm.cross_iff (hsf : IsStandardForm ιA ιC q Γ n γ pt)
    (hq : ∀ ξ, OrderCond (q ξ)) (hdisj : IsDisjointSeq q) {ξ η : Omega1.{u}} (hξ : ξ ∈ Γ)
    (hη : η ∈ Γ) (hξη : ξ < η) {E : Set Omega1.{u}} (hresp : ∀ ε ∈ E, Respects ιA ιC (q ξ) ε)
    {ε₁ : Omega1.{u}} (hε₁ : ε₁ ∈ E) (hε₁ξ : ε₁ < ξ)
    (hdiag : ∀ b, deltaA ιA (pt ξ b).1 (pt η b).1 < ε₁ ∧ deltaA ιC (pt ξ b).2 (pt η b).2 < ε₁)
    (hD : ∀ b, ∀ ε ∈ E,
      (deltaA ιA (pt ξ b).1 (pt η b).1 < ε ↔ deltaA ιC (pt ξ b).2 (pt η b).2 < ε))
    (a b : Fin n) (ε : Omega1.{u}) (hε : ε ∈ E) :
    deltaA ιA (pt ξ a).1 (pt η b).1 < ε ↔ deltaA ιC (pt ξ a).2 (pt η b).2 < ε := by
  by_cases hab : a = b
  · subst hab
    exact hD a ε hε
  have hxa := hsf.fst_ne hξ hab
  have hya := hsf.snd_ne hq hξ hab
  obtain ⟨hxb, hyb⟩ := hsf.ne_of_ne hdisj hξ hη hξη.ne b b
  have hR2 := fun ε hε ↦ (hresp ε hε).2 _ (hsf.mem hξ a) _ (hsf.mem hξ b) hxa
  by_cases hsmall : deltaA ιA (pt ξ a).1 (pt ξ b).1 < ξ
  · -- (2): the splitting levels inside `q_ξ` are below `γ`, hence below the diagonal ones
    obtain ⟨h1, h2⟩ := hsf.inner ξ hξ a b hab hsmall
    obtain ⟨⟨h3, -⟩, ⟨h4, -⟩⟩ := hsf.cross ξ hξ η hη hξη b
    have eA := deltaA_eq_of_deltaA_lt (ι := ιA) hxa.symm hxb
      (by rw [deltaA_symm]; exact h1.trans h3)
    have eC := deltaA_eq_of_deltaA_lt (ι := ιC) hya.symm hyb
      (by rw [deltaA_symm]; exact h2.trans h4)
    rw [deltaA_symm (pt ξ a).1, eA, deltaA_symm (pt ξ b).1, deltaA_symm (pt ξ a).2, eC,
      deltaA_symm (pt ξ b).2]
    exact hR2 ε hε
  · -- the splitting level inside `q_ξ` is `≥ ξ > ε₁`, above the diagonal ones
    push Not at hsmall
    have hC1 : ε₁ ≤ deltaA ιC (pt ξ a).2 (pt ξ b).2 :=
      not_lt.mp fun h ↦ absurd ((hR2 ε₁ hε₁).mpr h) (not_lt.mpr (hε₁ξ.le.trans hsmall))
    have eA := deltaA_eq_of_deltaA_lt (ι := ιA) hxb hxa.symm (by
      rw [deltaA_symm (pt ξ b).1 (pt ξ a).1]
      exact (hdiag b).1.trans (hε₁ξ.trans_le hsmall))
    have eC := deltaA_eq_of_deltaA_lt (ι := ιC) hyb hya.symm (by
      rw [deltaA_symm (pt ξ b).2 (pt ξ a).2]
      exact (hdiag b).2.trans_le hC1)
    rw [eA, eC]
    exact hD b ε hε

/-- Under the hypotheses of `IsStandardForm.cross_iff` for `q_ξ` and `q_η`, the union `q_ξ ∪ q_η`
respects `E`. -/
theorem IsStandardForm.respects_union (hsf : IsStandardForm ιA ιC q Γ n γ pt)
    (hq : ∀ ξ, OrderCond (q ξ)) (hdisj : IsDisjointSeq q) {ξ η : Omega1.{u}} (hξ : ξ ∈ Γ)
    (hη : η ∈ Γ) (hξη : ξ < η) {E : Set Omega1.{u}} (hrξ : ∀ ε ∈ E, Respects ιA ιC (q ξ) ε)
    (hrη : ∀ ε ∈ E, Respects ιA ιC (q η) ε)
    {ε₁ : Omega1.{u}} (hε₁ : ε₁ ∈ E) (hε₁ξ : ε₁ < ξ)
    (hdiag : ∀ b, deltaA ιA (pt ξ b).1 (pt η b).1 < ε₁ ∧ deltaA ιC (pt ξ b).2 (pt η b).2 < ε₁)
    (hD : ∀ b, ∀ ε ∈ E,
      (deltaA ιA (pt ξ b).1 (pt η b).1 < ε ↔ deltaA ιC (pt ξ b).2 (pt η b).2 < ε)) :
    ∀ ε ∈ E, Respects ιA ιC (q ξ ∪ q η) ε := by
  intro ε hε
  have key := hsf.cross_iff hq hdisj hξ hη hξη hrξ hε₁ hε₁ξ hdiag hD
  refine ⟨fun p hp ↦ ?_, fun p hp p' hp' hne ↦ ?_⟩
  · rcases Finset.mem_union.mp hp with hp | hp
    · exact (hrξ ε hε).1 p hp
    · exact (hrη ε hε).1 p hp
  · rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hp' with hp' | hp'
    · exact (hrξ ε hε).2 p hp p' hp' hne
    · obtain ⟨a, rfl⟩ := hsf.exists_eq hξ hp
      obtain ⟨b, rfl⟩ := hsf.exists_eq hη hp'
      exact key a b ε hε
    · obtain ⟨b, rfl⟩ := hsf.exists_eq hη hp
      obtain ⟨a, rfl⟩ := hsf.exists_eq hξ hp'
      rw [deltaA_symm (pt η b).1, deltaA_symm (pt η b).2]
      exact key a b ε hε
    · exact (hrη ε hε).2 p hp p' hp' hne

/-- The end of the proof of Lemma 3.7 (Moore 2009): a sequence of disjoint elements of `Q₀` in
standard form has a club `E_q⃗` such that every club `E` with `E ∖ E_q⃗` countable is fast enough
for the sequence. Only items (2) and (3) of standard form are used, and neither (H) nor the
Countryman property beyond `C` being Aronszajn. -/
theorem exists_club_isFastEnoughFor_of_isStandardForm (hA : Order.IsAronszajnLine A)
    (hC : Order.IsAronszajnLine C) (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u})
    (q : Omega1.{u} → Finset (A × C)) (hq : ∀ ξ, OrderCond (q ξ)) (hdisj : IsDisjointSeq q)
    {Γ : Set Omega1.{u}} {n : ℕ} {γ : Omega1.{u}} {pt : Omega1.{u} → Fin n → A × C}
    (hΓ : ¬ Γ.Countable) (hsf : IsStandardForm ιA ιC q Γ n γ pt) :
    ∃ Eq : Set Omega1.{u}, IsClub Eq ∧
      ∀ E : Set Omega1.{u}, IsClub E → (E \ Eq).Countable → IsFastEnoughFor ιA ιC E q Γ := by
  have hxs : ∀ i, InjOn (fun ν ↦ (pt ν i).1) Γ := fun i ν hν ν' hν' h ↦ by
    by_contra hne
    exact (hsf.ne_of_ne hdisj hν hν' hne i i).1 h
  have hys : ∀ i, InjOn (fun ν ↦ (pt ν i).2) Γ := fun i ν hν ν' hν' h ↦ by
    by_contra hne
    exact (hsf.ne_of_ne hdisj hν hν' hne i i).2 h
  choose Nf hNf using fun β ↦ exists_band hA hC ιA ιC hΓ _ _ hxs hys β
  refine ⟨closurePoints {Nf}, isClub_closurePoints (countable_singleton _), ?_⟩
  intro E hE hEc hresp α
  obtain ⟨β0, hβ0⟩ := Omega1.exists_gt_of_countable hEc
  set β := max β0 α with hβ
  set ε₁ := nextE E (Nf β) with hε₁
  have hε₁E : ε₁ ∈ E := nextE_mem hE.isCofinal _
  obtain ⟨ξ, hξ, η, hη, hM, hξη, hband⟩ := hNf β (max α ε₁)
  have hαξ : α < ξ := (le_max_left _ _).trans_lt hM
  have hD : ∀ b, ∀ ε ∈ E,
      (deltaA ιA (pt ξ b).1 (pt η b).1 < ε ↔ deltaA ιC (pt ξ b).2 (pt η b).2 < ε) := by
    intro b ε hε
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hband b
    by_cases hεβ : ε ≤ β
    · exact iff_of_false (not_lt.mpr (hεβ.trans h1)) (not_lt.mpr (hεβ.trans h3))
    · push Not at hεβ
      have hεq : ε ∈ closurePoints {Nf} := by
        by_contra hn
        exact absurd ((hβ0 ε ⟨hε, hn⟩).trans_le (le_max_left _ _)) (not_lt.mpr hεβ.le)
      have hN := hεq.2 Nf (mem_singleton _) β hεβ
      exact iff_of_true (h2.trans hN) (h4.trans hN)
  refine ⟨ξ, hξ, η, hη, hαξ, hαξ.trans hξη, hξη.ne,
    hsf.respects_union hq hdisj hξ hη hξη (hresp ξ hξ) (hresp η hη) hε₁E
      ((le_max_right _ _).trans_lt hM) (fun b ↦ ?_) hD⟩
  have hlt := lt_nextE hE.isCofinal (Nf β)
  exact ⟨(hband b).1.2.trans hlt, (hband b).2.2.trans hlt⟩

end StandardForm

end Moore2009
