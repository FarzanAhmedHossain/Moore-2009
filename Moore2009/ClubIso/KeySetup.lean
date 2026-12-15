/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.ClubIso.Poset
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.CCC

/-!
# The non c.c.c. case: separating and pressing down

Preparation for `Moore2009/ClubIso/KeyLemma.lean`. Given an uncountable antichain `𝒜` of the
agreement poset (`Moore2009.Orient.AgreeCond`):

* `Moore2009.Orient.exists_levelSep`: an `ω₁`-sequence `q ν ∈ 𝒜` such that `q ν` has a node of
  length `≥ ν`;
* `Moore2009.Orient.exists_sepClub`: a club `F ⊆ acc E` on which `q ν` lies below `μ` for
  `ν < μ` in `F`;
* `Moore2009.Orient.exists_fodor`: Fodor's lemma gives `ζ ∈ E` and an uncountable `S₁ ⊆ F` such
  that, for `ν ∈ S₁`, the short nodes of `q ν` are shorter than `ζ`, and two long nodes of `q ν`
  with the same restriction to `ζ` have the same restriction to `ν`.
-/

@[expose] public section

universe u

namespace Moore2009.Orient

open Set Order Cardinal
open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

variable {β : Type}

/-- Above every bound an uncountable set of countable ordinals keeps uncountably many elements. -/
theorem not_countable_gt {S : Set Omega1.{u}} (hS : ¬ S.Countable) (M : Omega1.{u}) :
    ¬ {ξ | ξ ∈ S ∧ M < ξ}.Countable := by
  intro h
  refine hS ((h.union (Omega1.countable_Iic M)).mono fun ξ hξ ↦ ?_)
  rcases le_or_gt ξ M with h' | h'
  · exact Or.inr h'
  · exact Or.inl ⟨hξ, h'⟩

section Sep

variable {L1 L2 : Type*} [LinearOrder L1] [LinearOrder L2] {Y : Set (Node.{u} β)}
  {κ1 : Node.{u} β → L1} {κ2 : Node.{u} β → L2}

/-- An uncountable family of conditions has, for every `ν`, a member with a node of length
`≥ ν`. -/
theorem exists_levelSep {U : Set (Node.{u} β)} (hU : IsATree U) (hYU : Y ⊆ U)
    {𝒜 : Set (AgreeCond Y κ1 κ2)} (h𝒜u : ¬ 𝒜.Countable) :
    ∃ q : Omega1.{u} → AgreeCond Y κ1 κ2, (∀ ν, q ν ∈ 𝒜) ∧
      ∀ ν, ∃ s ∈ (q ν).carrier, ν ≤ s.len := by
  have h : ∀ ν : Omega1.{u}, ∃ p ∈ 𝒜, ∃ s ∈ p.carrier, ν ≤ s.len := by
    intro ν
    by_contra hcon
    push Not at hcon
    have hK : {F : Finset (Node.{u} β) | (F : Set (Node.{u} β)) ⊆ {t ∈ U | t.len < ν}}.Countable :=
      ClubIso.countable_setOf_finset_subset (countable_setOf_len_lt hU.countable_level ν)
    refine h𝒜u ((hK.preimage_of_injOn (f := fun p : AgreeCond Y κ1 κ2 ↦ p.carrier)
      fun p _ p' _ h ↦ AgreeCond.ext h).mono fun p hp ↦ ?_)
    intro s hs
    exact ⟨hYU (p.subset hs), hcon p hp s hs⟩
  choose q hq s hs hνs using h
  exact ⟨q, hq, fun ν ↦ ⟨s ν, hs ν, hνs ν⟩⟩

/-- A club `F ⊆ acc E` along which the conditions `q ν` are separated: for `ν < μ` in `F`, all
nodes of `q ν` are shorter than `μ`. -/
theorem exists_sepClub (q : Omega1.{u} → AgreeCond Y κ1 κ2) {E : Set Omega1.{u}} (hE : IsClub E) :
    ∃ F : Set Omega1.{u}, IsClub F ∧ F ⊆ acc E ∧
      ∀ ν ∈ F, ∀ μ ∈ F, ν < μ → ∀ s ∈ (q ν).carrier, s.len < μ := by
  let h : Omega1.{u} → Omega1.{u} := fun ν ↦ succ ((q ν).carrier.sup fun s ↦ s.len)
  refine ⟨acc E ∩ {δ | ∀ n : ℕ, ∀ ζ < δ, (fun _ ↦ h) n ζ < δ},
    Omega1.isClub_inter (isClub_acc hE) (isClub_setOf_forall_lt fun _ ↦ h),
    inter_subset_left, fun ν _ μ hμ hνμ s hs ↦ ?_⟩
  calc s.len ≤ (q ν).carrier.sup fun s ↦ s.len := Finset.le_sup (f := fun s ↦ s.len) hs
    _ < h ν := lt_succ _
    _ < μ := hμ.2 0 ν hνμ

end Sep

/-- **Pressing down.** For finite sets `c ν` of nodes and a club `F ⊆ acc E` there are `ζ ∈ E`
and an uncountable `S₁ ⊆ F` above `ζ` such that, for `ν ∈ S₁`, the nodes of `c ν` shorter than
`ν` are shorter than `ζ`, and two nodes of `c ν` of length `≥ ν` with the same restriction to `ζ`
have the same restriction to `ν`. -/
theorem exists_fodor (c : Omega1.{u} → Finset (Node.{u} β)) {E F : Set Omega1.{u}}
    (hE : IsClub E) (hF : IsClub F) (hFE : F ⊆ acc E) :
    ∃ ζ ∈ E, ∃ S1 ⊆ F, ¬ S1.Countable ∧ (∀ ν ∈ S1, ζ < ν) ∧
      (∀ ν ∈ S1, ∀ s ∈ c ν, s.len < ν → s.len < ζ) ∧
      (∀ ν ∈ S1, ∀ a ∈ c ν, ∀ a' ∈ c ν, ν ≤ a.len → ν ≤ a'.len →
        a.trunc ζ = a'.trunc ζ → a.trunc ν = a'.trunc ν) := by
  classical
  have hlimF : ∀ ν ∈ F, IsSuccLimit ν := fun ν hν ↦ isSuccLimit_of_mem_acc (hFE hν)
  have hbotF : ∀ ν ∈ F, (⊥ : Omega1.{u}) < ν := fun ν hν ↦
    bot_lt_iff_ne_bot.mpr fun h0 ↦ (hlimF ν hν).1 (h0 ▸ isMin_bot)
  let X : Omega1.{u} → Finset (Node.{u} β) := fun ν ↦
    ((c ν).filter fun a ↦ ν ≤ a.len).image fun a ↦ a.trunc ν
  have hX : ∀ ν, ∀ x ∈ X ν, x.len = ν := by
    intro ν x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact Node.len_trunc_of_le (Finset.mem_filter.mp ha).2
  have h0 : ∀ ν : Omega1.{u}, ∃ ζ0 : Omega1.{u}, ν ∈ F → ζ0 < ν ∧
      ∀ α, ζ0 ≤ α → ∀ x ∈ X ν, ∀ x' ∈ X ν, x.trunc α = x'.trunc α → x = x' := by
    intro ν
    by_cases hν : ν ∈ F
    · obtain ⟨ζ0, hζ0, h⟩ := ClubIso.Node.exists_trunc_injOn (hlimF ν hν) (X ν) (hX ν)
      exact ⟨ζ0, fun _ ↦ ⟨hζ0, h⟩⟩
    · exact ⟨⊥, fun h ↦ absurd h hν⟩
  choose ζ0 hζ0 using h0
  let g : Omega1.{u} → Omega1.{u} := fun ν ↦
    max (ζ0 ν) (((c ν).filter fun s ↦ s.len < ν).sup fun s ↦ s.len)
  have hg : ∀ ν ∈ F, g ν < ν := fun ν hν ↦
    max_lt (hζ0 ν hν).1 ((Finset.sup_lt_iff (hbotF ν hν)).mpr fun s hs ↦
      (Finset.mem_filter.mp hs).2)
  obtain ⟨γ0, hS0⟩ := exists_isStationary_preimage_singleton Omega1.cof_ne_aleph0
    (hF.isStationary Omega1.cof_ne_aleph0) hg
  have hζE : nextE E γ0 ∈ E := nextE_mem hE.isCofinal γ0
  have hγζ : γ0 < nextE E γ0 := lt_nextE hE.isCofinal γ0
  have hS1 : ¬ {ν | ν ∈ F ∩ g ⁻¹' {γ0} ∧ γ0 < ν}.Countable :=
    not_countable_gt (Minimality.not_countable_of_isStationary hS0) γ0
  have hζν : ∀ ν ∈ {ν | ν ∈ F ∩ g ⁻¹' {γ0} ∧ γ0 < ν}, nextE E γ0 < ν := by
    rintro ν ⟨⟨hνF, -⟩, hγν⟩
    obtain ⟨ξ, hξE, hγξ, hξν⟩ := (mem_acc.mp (hFE hνF)).2 γ0 hγν
    exact (nextE_le hξE hγξ).trans_lt hξν
  refine ⟨nextE E γ0, hζE, {ν | ν ∈ F ∩ g ⁻¹' {γ0} ∧ γ0 < ν}, fun ν hν ↦ hν.1.1, hS1, hζν,
    ?_, ?_⟩
  · rintro ν ⟨⟨hνF, hgν⟩, hγν⟩ s hs hsν
    have hgν' : g ν = γ0 := hgν
    calc s.len ≤ ((c ν).filter fun s ↦ s.len < ν).sup fun s ↦ s.len :=
          Finset.le_sup (f := fun s ↦ s.len) (Finset.mem_filter.mpr ⟨hs, hsν⟩)
      _ ≤ g ν := le_max_right _ _
      _ = γ0 := hgν'
      _ < nextE E γ0 := hγζ
  · intro ν hν a ha a' ha' hνa hνa' heq
    obtain ⟨⟨hνF, hgν⟩, hγν⟩ := hν
    have hgν' : g ν = γ0 := hgν
    have hle : ζ0 ν ≤ nextE E γ0 :=
      ((le_max_left _ _).trans hgν'.le).trans hγζ.le
    have hxa : a.trunc ν ∈ X ν := Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hνa⟩, rfl⟩
    have hxa' : a'.trunc ν ∈ X ν :=
      Finset.mem_image.mpr ⟨a', Finset.mem_filter.mpr ⟨ha', hνa'⟩, rfl⟩
    have hζν' := hζν ν ⟨⟨hνF, hgν⟩, hγν⟩
    refine (hζ0 ν hνF).2 _ hle _ hxa _ hxa' ?_
    rw [ClubIso.Node.trunc_trunc_of_le a hζν'.le, ClubIso.Node.trunc_trunc_of_le a' hζν'.le, heq]

end Moore2009.Orient
