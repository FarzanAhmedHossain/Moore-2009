/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.Defs
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.CCC
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.EmbedOfH.Baumgartner

/-!
# Uncountable antichains of splitting nodes (the use of Fact 2.4 in the proof of Lemma 3.4)

Item (3) of Moore's standard form asks for `Δ(ξ_i, η_i) < ξ` whenever `ξ < η` are in `Γ`: in the
tree `T_A` the nodes of the points `ξ_i` at the levels `ξ` must form an antichain. Moore obtains
this from (H) and Fact 2.4 (a Countryman line has no Souslin suborder). We prove the instance
that is needed, directly:

* `exists_thin`: for `f : ω₁ → ω₁`, every uncountable `S` has an uncountable `S'` with `f ξ < η`
  for `ξ < η` in `S'`.
* `exists_pairwise_disjoint`: in a Countryman line `C`, an uncountable family of nonempty convex
  sets `M ξ` (`ξ ∈ S`) which is a tree under reverse inclusion (for `ξ < η`, `M η ⊆ M ξ` or the two
  are disjoint) and has no uncountable branch has an uncountable pairwise disjoint subfamily. This
  is the Souslin-tree argument behind Fact 2.4: otherwise one finds, below club many nodes, two
  points `y < z` and a node all of whose points lie strictly between them; a chain of `C²`
  containing uncountably many pairs `(y, z)` then contradicts the absence of uncountable
  antichains.
* `exists_deltaA_lt_of_embedding`: if `L` is an Aronszajn line, `C ↪o L` with `C` Countryman, and
  `x ξ` (`ξ ∈ S`) are distinct points of the copy of `C`, then uncountably many `ξ` satisfy
  `Δ_L(x ξ, x η) < ξ` for `ξ < η` (apply the previous item to the preimages of the classes
  `[x ξ]_{~ξ}`; an uncountable branch would be a coherent branch, excluded by the MR package's
  `not_coherent_branch`). With `L = C` this is Fact 2.4 for `C`; with (H) it gives it for `A`.
-/

@[expose] public section

universe u

namespace Moore2009

open Set Order
open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

/-- **Thinning**: for `f : ω₁ → ω₁`, every uncountable `S ⊆ ω₁` has an uncountable `S' ⊆ S` with
`f ξ < η` for all `ξ < η` in `S'`. -/
theorem exists_thin {S : Set Omega1.{u}} (hS : ¬ S.Countable) (f : Omega1.{u} → Omega1.{u}) :
    ∃ S' ⊆ S, ¬ S'.Countable ∧ ∀ ξ ∈ S', ∀ η ∈ S', ξ < η → f ξ < η := by
  refine ⟨{ξ | ξ ∈ S ∧ ∀ ζ ∈ S, ζ < ξ → f ζ < ξ}, fun ξ h ↦ h.1, ?_,
    fun ξ hξ η hη h ↦ hη.2 ξ hξ.1 h⟩
  intro hc
  obtain ⟨b, hb⟩ := Omega1.exists_gt_of_countable hc
  obtain ⟨δ, hδ, hbδ⟩ := (isClub_closurePoints (countable_singleton f)).isCofinal b
  have hne : {ξ | ξ ∈ S ∧ δ ≤ ξ}.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    refine hS ((Omega1.countable_Iio δ).mono fun ξ hξ ↦ ?_)
    by_contra h'
    have : ξ ∈ {ξ | ξ ∈ S ∧ δ ≤ ξ} := ⟨hξ, not_lt.mp h'⟩
    rw [h] at this
    exact this
  have hξ := csInf_mem hne
  refine (hb _ ⟨hξ.1, fun ζ hζ hζξ ↦ ?_⟩).not_ge (hbδ.trans hξ.2)
  have hζδ : ζ < δ := lt_of_not_ge fun h ↦
    (csInf_le' (s := {ξ | ξ ∈ S ∧ δ ≤ ξ}) (show ζ ∈ {ξ | ξ ∈ S ∧ δ ≤ ξ} from ⟨hζ, h⟩)).not_gt hζξ
  exact (hδ.2 f (mem_singleton f) ζ hζδ).trans_le hξ.2

section Convex

variable {C : Type u} [LinearOrder C]

/-- If `x < y < z` with `x ∈ X`, `y ∈ Y`, `z ∈ Z`, `Y` convex and disjoint from `X` and `Z`, then
every point of `Y` lies strictly between `x` and `z`. -/
theorem between_of_ordConnected {X Y Z : Set C} (hY : Y.OrdConnected) (hXY : Disjoint X Y)
    (hZY : Disjoint Z Y) {x y z : C} (hx : x ∈ X) (hy : y ∈ Y) (hz : z ∈ Z) (hxy : x < y)
    (hyz : y < z) : ∀ w ∈ Y, x < w ∧ w < z := by
  intro w hw
  constructor
  · by_contra h
    push Not at h
    exact disjoint_left.mp hXY hx (hY.out hw hy ⟨h, hxy.le⟩)
  · by_contra h
    push Not at h
    exact disjoint_left.mp hZY hz (hY.out hy hw ⟨hyz.le, h⟩)

/-- Of three pairwise disjoint nonempty convex sets, one lies strictly between a point of another
and a point of the third. -/
theorem exists_between_of_three {P₁ P₂ P₃ : Set C} (h₁ : P₁.OrdConnected) (h₂ : P₂.OrdConnected)
    (h₃ : P₃.OrdConnected) (h₁₂ : Disjoint P₁ P₂) (h₁₃ : Disjoint P₁ P₃) (h₂₃ : Disjoint P₂ P₃)
    {p₁ p₂ p₃ : C} (hp₁ : p₁ ∈ P₁) (hp₂ : p₂ ∈ P₂) (hp₃ : p₃ ∈ P₃) :
    ∃ y ∈ P₁ ∪ P₂ ∪ P₃, ∃ z ∈ P₁ ∪ P₂ ∪ P₃, ∃ Q ∈ ({P₁, P₂, P₃} : Set (Set C)),
      ∀ w ∈ Q, y < w ∧ w < z := by
  have n₁₂ : p₁ ≠ p₂ := fun h ↦ disjoint_left.mp h₁₂ hp₁ (h ▸ hp₂)
  have n₁₃ : p₁ ≠ p₃ := fun h ↦ disjoint_left.mp h₁₃ hp₁ (h ▸ hp₃)
  have n₂₃ : p₂ ≠ p₃ := fun h ↦ disjoint_left.mp h₂₃ hp₂ (h ▸ hp₃)
  have m₁ : p₁ ∈ P₁ ∪ P₂ ∪ P₃ := Or.inl (Or.inl hp₁)
  have m₂ : p₂ ∈ P₁ ∪ P₂ ∪ P₃ := Or.inl (Or.inr hp₂)
  have m₃ : p₃ ∈ P₁ ∪ P₂ ∪ P₃ := Or.inr hp₃
  have q₁ : P₁ ∈ ({P₁, P₂, P₃} : Set (Set C)) := Or.inl rfl
  have q₂ : P₂ ∈ ({P₁, P₂, P₃} : Set (Set C)) := Or.inr (Or.inl rfl)
  have q₃ : P₃ ∈ ({P₁, P₂, P₃} : Set (Set C)) := Or.inr (Or.inr rfl)
  rcases lt_or_gt_of_ne n₁₂ with a | a <;> rcases lt_or_gt_of_ne n₁₃ with b | b <;>
    rcases lt_or_gt_of_ne n₂₃ with c | c
  · exact ⟨p₁, m₁, p₃, m₃, P₂, q₂, between_of_ordConnected h₂ h₁₂ h₂₃.symm hp₁ hp₂ hp₃ a c⟩
  · exact ⟨p₁, m₁, p₂, m₂, P₃, q₃, between_of_ordConnected h₃ h₁₃ h₂₃ hp₁ hp₃ hp₂ b c⟩
  · exact absurd (a.trans c) (not_lt.mpr b.le)
  · exact ⟨p₃, m₃, p₂, m₂, P₁, q₁, between_of_ordConnected h₁ h₁₃.symm h₁₂.symm hp₃ hp₁ hp₂ b a⟩
  · exact ⟨p₂, m₂, p₃, m₃, P₁, q₁, between_of_ordConnected h₁ h₁₂.symm h₁₃.symm hp₂ hp₁ hp₃ a b⟩
  · exact absurd (c.trans a) (not_lt.mpr b.le)
  · exact ⟨p₂, m₂, p₁, m₁, P₃, q₃, between_of_ordConnected h₃ h₂₃ h₁₃ hp₂ hp₃ hp₁ c b⟩
  · exact ⟨p₃, m₃, p₁, m₁, P₂, q₂, between_of_ordConnected h₂ h₂₃.symm h₁₂ hp₃ hp₂ hp₁ c a⟩

end Convex

/-! ### The Souslin-tree argument -/

section Core

variable {C : Type u} [LinearOrder C]

/-- **Core of Fact 2.4**: in a Countryman line, an uncountable tree (under reverse inclusion) of
nonempty convex sets without uncountable branches has an uncountable antichain. -/
theorem exists_pairwise_disjoint (hC : IsCountryman C) {S : Set Omega1.{u}} (hS : ¬ S.Countable)
    (M : Omega1.{u} → Set C) (c : Omega1.{u} → C) (hc : ∀ ξ ∈ S, c ξ ∈ M ξ)
    (hconv : ∀ ξ ∈ S, (M ξ).OrdConnected)
    (htree : ∀ ξ ∈ S, ∀ η ∈ S, ξ < η → M η ⊆ M ξ ∨ Disjoint (M ξ) (M η))
    (hchain : ∀ S' ⊆ S, ¬ S'.Countable → ∃ ξ ∈ S', ∃ η ∈ S', ξ < η ∧ ¬ M η ⊆ M ξ) :
    ∃ S' ⊆ S, ¬ S'.Countable ∧ ∀ ξ ∈ S', ∀ η ∈ S', ξ < η → Disjoint (M ξ) (M η) := by
  classical
  by_contra h
  push Not at h
  -- every set of pairwise non-nested nodes is countable
  have hanti : ∀ W ⊆ S, (∀ ξ ∈ W, ∀ η ∈ W, ξ < η → ¬ M η ⊆ M ξ) → W.Countable := by
    intro W hWS hW
    by_contra hWc
    obtain ⟨ξ, hξ, η, hη, hξη, hnd⟩ := h W hWS hWc
    rcases htree ξ (hWS hξ) η (hWS hη) hξη with h1 | h1
    · exact hW ξ hξ η hη hξη h1
    · exact hnd h1
  set Succ : Omega1.{u} → Set Omega1.{u} := fun ξ ↦ {η | η ∈ S ∧ ξ < η ∧ M η ⊆ M ξ}
    with hSucc
  set G := {ξ | ξ ∈ S ∧ ¬ (Succ ξ).Countable} with hG
  -- all but countably many nodes have uncountably many successors
  have hSG : (S \ G).Countable := by
    set Mn := {ξ | ξ ∈ S \ G ∧ ∀ ζ ∈ S \ G, ζ < ξ → ¬ M ξ ⊆ M ζ} with hMn
    have hMnc : Mn.Countable := hanti Mn (fun ξ hξ ↦ hξ.1.1) fun ξ hξ η hη hξη ↦
      hη.2 ξ hξ.1 hξη
    refine (hMnc.union (hMnc.biUnion (t := fun ζ _ ↦ Succ ζ) fun ζ hζ ↦ ?_)).mono ?_
    · by_contra hc
      exact hζ.1.2 ⟨hζ.1.1, hc⟩
    intro ξ hξ
    set P := {ζ | ζ ∈ S \ G ∧ (ζ = ξ ∨ (ζ < ξ ∧ M ξ ⊆ M ζ))} with hP
    have hPne : P.Nonempty := ⟨ξ, hξ, Or.inl rfl⟩
    have hζ0 := csInf_mem hPne
    have hmin : sInf P ∈ Mn := by
      refine ⟨hζ0.1, fun ζ hζ hζlt hsub ↦ ?_⟩
      have hζP : ζ ∈ P := by
        refine ⟨hζ, Or.inr ?_⟩
        rcases hζ0.2 with h0 | ⟨h0, h0'⟩
        · rw [h0] at hζlt hsub
          exact ⟨hζlt, hsub⟩
        · exact ⟨hζlt.trans h0, h0'.trans hsub⟩
      exact (csInf_le' hζP).not_gt hζlt
    rcases hζ0.2 with h0 | ⟨h0, h0'⟩
    · exact Or.inl (h0 ▸ hmin)
    · exact Or.inr (mem_biUnion hmin ⟨hξ.1, h0, h0'⟩)
  have hGS : G ⊆ S := fun ξ hξ ↦ hξ.1
  have hGc : ¬ G.Countable := fun hc ↦ hS ((hc.union hSG).mono fun ξ hξ ↦ by
    by_cases h' : ξ ∈ G
    · exact Or.inl h'
    · exact Or.inr ⟨hξ, h'⟩)
  have hSuccG : ∀ ξ ∈ G, ¬ (Succ ξ ∩ G).Countable := fun ξ hξ hc ↦ hξ.2 ((hc.union hSG).mono
    fun η hη ↦ by
      by_cases h' : η ∈ G
      · exact Or.inl ⟨hη, h'⟩
      · exact Or.inr ⟨hη.1, h'⟩)
  -- below every node of `G` there are two disjoint nodes of `G`
  have hsplit : ∀ ξ ∈ G, ∃ u ∈ Succ ξ ∩ G, ∃ v ∈ Succ ξ ∩ G, Disjoint (M u) (M v) := by
    intro ξ hξ
    obtain ⟨u, hu, v, hv, huv, hn⟩ := hchain (Succ ξ ∩ G) (fun η hη ↦ hη.1.1) (hSuccG ξ hξ)
    rcases htree u hu.1.1 v hv.1.1 huv with h1 | h1
    · exact absurd h1 hn
    · exact ⟨u, hu, v, hv, h1⟩
  -- below every node of `G`: two points `y < z` and a node strictly between them
  have hthree : ∀ ξ, ∃ y z : C, ∃ m : Omega1.{u}, ξ ∈ G →
      m ∈ Succ ξ ∩ G ∧ y ∈ M ξ ∧ z ∈ M ξ ∧ ∀ w ∈ M m, y < w ∧ w < z := by
    intro ξ
    by_cases hξ : ξ ∈ G
    swap
    · exact ⟨c ξ, c ξ, ξ, fun h' ↦ absurd h' hξ⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, hu⟩ := hsplit ξ hξ
    obtain ⟨v₁, hv₁, v₂, hv₂, hv⟩ := hsplit u₁ hu₁.2
    have hvξ : ∀ v ∈ Succ u₁ ∩ G, v ∈ Succ ξ ∩ G := fun v hv ↦
      ⟨⟨hv.1.1, hu₁.1.2.1.trans hv.1.2.1, hv.1.2.2.trans hu₁.1.2.2⟩, hv.2⟩
    have hd : ∀ v ∈ Succ u₁ ∩ G, Disjoint (M v) (M u₂) := fun v hv ↦
      hu.mono_left hv.1.2.2
    obtain ⟨y, hy, z, hz, Q, hQ, hQyz⟩ := exists_between_of_three (hconv _ hv₁.1.1)
      (hconv _ hv₂.1.1) (hconv _ hu₂.1.1) hv (hd v₁ hv₁) (hd v₂ hv₂) (hc _ hv₁.1.1)
      (hc _ hv₂.1.1) (hc _ hu₂.1.1)
    have hsub : ∀ w ∈ M v₁ ∪ M v₂ ∪ M u₂, w ∈ M ξ := by
      rintro w ((hw | hw) | hw)
      · exact (hvξ v₁ hv₁).1.2.2 hw
      · exact (hvξ v₂ hv₂).1.2.2 hw
      · exact hu₂.1.2.2 hw
    rcases hQ with rfl | rfl | rfl
    · exact ⟨y, z, v₁, fun _ ↦ ⟨hvξ v₁ hv₁, hsub y hy, hsub z hz, hQyz⟩⟩
    · exact ⟨y, z, v₂, fun _ ↦ ⟨hvξ v₂ hv₂, hsub y hy, hsub z hz, hQyz⟩⟩
    · exact ⟨y, z, u₂, fun _ ↦ ⟨hu₂, hsub y hy, hsub z hz, hQyz⟩⟩
  choose y z m hyzm using hthree
  -- one chain of `C²` contains uncountably many of the pairs `(y ξ, z ξ)`
  obtain ⟨-, K, hKcov, hKch⟩ := hC
  choose mK hmK using hKcov
  obtain ⟨k, hk⟩ := exists_not_countable_fiber hGc (fun ξ ↦ mK (y ξ, z ξ)) (Set.to_countable _)
  obtain ⟨G₂, hG₂, hG₂c, hthin⟩ := exists_thin hk m
  have hG₂G : ∀ ξ ∈ G₂, ξ ∈ G := fun ξ hξ ↦ (hG₂ hξ).1
  have hmlt : ∀ ξ ∈ G₂, ∀ η ∈ G₂, ξ < η → m ξ < m η := fun ξ hξ η hη hξη ↦
    (hthin ξ hξ η hη hξη).trans (hyzm η (hG₂G η hη)).1.1.2.1
  -- the nodes `m ξ`, `ξ ∈ G₂`, are pairwise non-nested
  have hnn : ∀ ξ ∈ G₂, ∀ η ∈ G₂, ξ < η → ¬ M (m η) ⊆ M (m ξ) := by
    intro ξ hξ η hη hξη hsub
    obtain ⟨⟨⟨hmξS, -, -⟩, -⟩, hyξ, hzξ, hbet⟩ := hyzm ξ (hG₂G ξ hξ)
    obtain ⟨⟨⟨hmηS, hηm, hmη⟩, -⟩, hyη, hzη, -⟩ := hyzm η (hG₂G η hη)
    have hηS : η ∈ S := hGS (hG₂G η hη)
    have hcm : c (m η) ∈ M (m η) := hc _ hmηS
    have hnest : M η ⊆ M (m ξ) := by
      rcases htree (m ξ) hmξS η hηS (hthin ξ hξ η hη hξη) with h1 | h1
      · exact h1
      · exact absurd h1 (not_disjoint_iff.mpr ⟨c (m η), hsub hcm, hmη hcm⟩)
    have h1 := hbet _ (hnest hyη)
    have h2 := hbet _ (hnest hzη)
    have hξk : mK (y ξ, z ξ) = k := (hG₂ hξ).2
    have hηk : mK (y η, z η) = k := (hG₂ hη).2
    have hpξ := hmK (y ξ, z ξ)
    have hpη := hmK (y η, z η)
    rw [hξk] at hpξ
    rw [hηk] at hpη
    have hne : (y ξ, z ξ) ≠ (y η, z η) := fun he ↦ (h1.1.ne) (congrArg Prod.fst he)
    rcases hKch k hpξ hpη hne with h3 | h3
    · exact absurd h3.2 (not_le.mpr h2.2)
    · exact absurd h3.1 (not_le.mpr h1.1)
  have hWc : (m '' G₂).Countable := by
    refine hanti _ (fun _ ⟨ξ, hξ, he⟩ ↦ he ▸ (hyzm ξ (hG₂G ξ hξ)).1.1.1) ?_
    rintro _ ⟨ξ, hξ, rfl⟩ _ ⟨η, hη, rfl⟩ hlt
    rcases lt_trichotomy ξ η with h1 | h1 | h1
    · exact hnn ξ hξ η hη h1
    · subst h1
      exact absurd hlt (lt_irrefl _)
    · exact absurd (hmlt η hη ξ hξ h1) (not_lt.mpr hlt.le)
  have hinj : InjOn m G₂ := fun ξ hξ η hη he ↦ by
    rcases lt_trichotomy ξ η with h1 | h1 | h1
    · exact absurd he (hmlt ξ hξ η hη h1).ne
    · exact h1
    · exact absurd he (hmlt η hη ξ hξ h1).ne'
  exact hG₂c (MapsTo.countable_of_injOn (mapsTo_image m G₂) hinj hWc)

end Core

theorem nonempty_of_not_countable' {α : Type*} {S : Set α} (hS : ¬ S.Countable) : S.Nonempty :=
  nonempty_iff_ne_empty.mpr fun h ↦ hS (h ▸ countable_empty)

/-- Above every bound, an uncountable set of countable ordinals keeps uncountably many
elements. -/
theorem exists_mem_gt_of_not_countable' {S : Set Omega1.{u}} (hS : ¬ S.Countable)
    (M : Omega1.{u}) : ¬ {ξ | ξ ∈ S ∧ M < ξ}.Countable := by
  intro h
  refine hS ((h.union (Omega1.countable_Iic M)).mono fun ξ hξ ↦ ?_)
  rcases le_or_gt ξ M with h' | h'
  · exact Or.inr h'
  · exact Or.inl ⟨hξ, h'⟩

/-! ### Splitting levels below the index -/

section Split

variable {L C : Type u} [LinearOrder L] [LinearOrder C]

/-- **Fact 2.4, in the form used for standard form**: let `L` be an Aronszajn line, `C` a
Countryman line with `e : C ↪o L`, and `x` injective on an uncountable `S` with values in the copy
`range e`. Then there is an uncountable `S' ⊆ S` with `Δ_L(x ξ, x η) < ξ` for all `ξ < η` in
`S'`. -/
theorem exists_deltaA_lt_of_embedding (hL : Order.IsAronszajnLine L) (ι : L ≃ Omega1.{u})
    (hC : IsCountryman C) (e : C ↪o L) {S : Set Omega1.{u}} (hS : ¬ S.Countable)
    (x : Omega1.{u} → L) (hx : InjOn x S) (hxe : ∀ ξ ∈ S, x ξ ∈ range e) :
    ∃ S' ⊆ S, ¬ S'.Countable ∧ ∀ ξ ∈ S', ∀ η ∈ S', ξ < η → deltaA ι (x ξ) (x η) < ξ := by
  classical
  have := hC.1
  have : Nonempty C := inferInstance
  have hpre : ∀ ξ, ∃ c : C, ξ ∈ S → e c = x ξ := fun ξ ↦ by
    by_cases hξ : ξ ∈ S
    · obtain ⟨c, hc⟩ := hxe ξ hξ
      exact ⟨c, fun _ ↦ hc⟩
    · exact ⟨Classical.arbitrary C, fun h ↦ absurd h hξ⟩
  choose c hc using hpre
  set M : Omega1.{u} → Set C := fun ξ ↦ e ⁻¹' {w | G2.Sim ι ξ (x ξ) w} with hM
  have hcM : ∀ ξ ∈ S, c ξ ∈ M ξ := fun ξ hξ ↦ by
    change G2.Sim ι ξ (x ξ) (e (c ξ))
    rw [hc ξ hξ]
    exact G2.sim_refl ξ _
  have hconv : ∀ ξ ∈ S, (M ξ).OrdConnected := by
    intro ξ _
    refine ⟨fun a ha b hb w hw ↦ ?_⟩
    change G2.Sim ι ξ (x ξ) (e w)
    have hab : G2.Sim ι ξ (e a) (e b) := (G2.Sim.symm ha).trans hb
    exact ha.trans (hab.of_between (e.monotone hw.1) (e.monotone hw.2)).1
  have hsimM : ∀ ξ ∈ S, ∀ η ∈ S, ξ < η → (G2.Sim ι ξ (x ξ) (x η) ↔ M η ⊆ M ξ) := by
    intro ξ hξ η hη hξη
    constructor
    · intro hs w hw
      exact hs.trans (G2.Sim.mono hw hξη.le)
    · intro hsub
      have h1 : G2.Sim ι ξ (x ξ) (e (c η)) := hsub (hcM η hη)
      rwa [hc η hη] at h1
  have htree : ∀ ξ ∈ S, ∀ η ∈ S, ξ < η → M η ⊆ M ξ ∨ Disjoint (M ξ) (M η) := by
    intro ξ hξ η hη hξη
    by_cases hs : G2.Sim ι ξ (x ξ) (x η)
    · exact Or.inl ((hsimM ξ hξ η hη hξη).mp hs)
    · refine Or.inr (disjoint_left.mpr fun w hw hw' ↦ hs ?_)
      exact (show G2.Sim ι ξ (x ξ) (e w) from hw).trans
        (G2.Sim.mono (show G2.Sim ι η (x η) (e w) from hw') hξη.le).symm
  have hchain : ∀ S' ⊆ S, ¬ S'.Countable → ∃ ξ ∈ S', ∃ η ∈ S', ξ < η ∧ ¬ M η ⊆ M ξ := by
    intro S' hS'S hS'
    by_contra hcon
    push Not at hcon
    have hcoh : ∀ ξ ∈ S', ∀ η ∈ S', ξ ≤ η → G2.Sim ι ξ (x ξ) (x η) := by
      intro ξ hξ η hη hξη
      rcases hξη.lt_or_eq with h1 | h1
      · exact (hsimM ξ (hS'S hξ) η (hS'S hη) h1).mpr (hcon ξ hξ η hη h1)
      · exact h1 ▸ G2.sim_refl ξ _
    have hne : ∀ γ : Omega1.{u}, {ξ | ξ ∈ S' ∧ γ < ξ}.Nonempty := fun γ ↦
      nonempty_of_not_countable' (exists_mem_gt_of_not_countable' hS' γ)
    let pick : Omega1.{u} → Omega1.{u} := fun γ ↦ sInf {ξ | ξ ∈ S' ∧ γ < ξ}
    have hpick : ∀ γ, pick γ ∈ S' ∧ γ < pick γ := fun γ ↦ csInf_mem (hne γ)
    have hpmono : ∀ γ γ', γ ≤ γ' → pick γ ≤ pick γ' := fun γ γ' h ↦
      csInf_le' ⟨(hpick γ').1, h.trans_lt (hpick γ').2⟩
    refine G2.not_coherent_branch (ι := ι) hL (fun γ ↦ x (pick γ)) (fun γ γ' hγ ↦ ?_) (fun γ ↦ ?_)
    · exact G2.Sim.mono (hcoh _ (hpick γ).1 _ (hpick γ').1 (hpmono γ γ' hγ)) (hpick γ).2.le
    · have hbad : {ξ | ξ ∈ S' ∧ ι (x ξ) < γ}.Countable :=
        MapsTo.countable_of_injOn (f := x) (t := {w | ι w < γ}) (fun _ h ↦ h.2)
          (hx.mono fun _ h ↦ hS'S h.1) ((Omega1.countable_Iio γ).preimage ι.injective)
      obtain ⟨η, ⟨hηS', hγη⟩, hηbad⟩ : ({ξ | ξ ∈ S' ∧ pick γ < ξ} \
          {ξ | ξ ∈ S' ∧ ι (x ξ) < γ}).Nonempty :=
        nonempty_of_not_countable' fun h ↦ exists_mem_gt_of_not_countable' hS' (pick γ)
          ((h.union hbad).mono fun ξ hξ ↦ by
            by_cases h' : ξ ∈ {ξ | ξ ∈ S' ∧ ι (x ξ) < γ}
            · exact Or.inr h'
            · exact Or.inl ⟨hξ, h'⟩)
      refine ⟨x η, G2.Sim.mono (hcoh _ (hpick γ).1 η hηS' hγη.le) (hpick γ).2.le, ?_⟩
      exact not_lt.mp fun h ↦ hηbad ⟨hηS', h⟩
  obtain ⟨S', hS'S, hS'c, hdisj⟩ := exists_pairwise_disjoint hC hS M c hcM hconv htree hchain
  refine ⟨S', hS'S, hS'c, fun ξ hξ η hη hξη ↦ ?_⟩
  have hns : ¬ G2.Sim ι ξ (x ξ) (x η) := fun hs ↦
    disjoint_left.mp (hdisj ξ hξ η hη hξη)
      ((hsimM ξ (hS'S hξ) η (hS'S hη) hξη).mp hs (hcM η (hS'S hη))) (hcM η (hS'S hη))
  exact (G2.deltaA_lt_of_not_sim hns).2

end Split

end Moore2009
