/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.ClubIso.Labels
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.BasisN.Thin
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom

/-!
# The agreement poset

For two labellings `κ1`, `κ2` of a set `Y` of nodes, `Moore2009.Orient.AgreeCond Y κ1 κ2` is the
poset of finite subsets of `Y` on which `κ1` and `κ2` agree (`Moore2009.Orient.Agree`), ordered by
reverse inclusion.

* `Moore2009.Orient.exists_compat_family_of_isDenseBelow`: `MA_ℵ₁` below a condition (for `ℵ₁`
  sets dense below a fixed `p₀` of a c.c.c. poset).
* `Moore2009.Orient.exists_agree_of_hasCCC`: under `MA_ℵ₁`, if `Y` is an uncountable subset of an
  Aronszajn tree and the agreement poset is c.c.c., then `κ1` and `κ2` agree on an uncountable
  `Y' ⊆ Y`.
-/

@[expose] public section

universe u

namespace Moore2009.Orient

open Set Order Cardinal
open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

variable {β : Type}

/-! ### `MA_ℵ₁` below a condition -/

/-- **`MA_ℵ₁` below a condition**: for a c.c.c. poset `P`, a condition `p₀` and `ℵ₁` sets dense
below `p₀`, there is a set of pairwise compatible conditions meeting all of them. (Apply `MA_ℵ₁`
to the cone below `p₀`.) -/
theorem exists_compat_family_of_isDenseBelow
    (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) {P : Type u} [Preorder P]
    (hccc : Order.HasCountableChainCondition P) (p0 : P) (D : Omega1.{u} → Set P)
    (hD : ∀ α, Forcing.IsDenseBelow p0 (D α)) :
    ∃ G : Set P, (∀ q ∈ G, ∀ q' ∈ G, Order.Compatible q q') ∧ ∀ α, (D α ∩ G).Nonempty := by
  have : Nonempty {q : P // q ≤ p0} := ⟨⟨p0, le_rfl⟩⟩
  have hcc : Order.HasCountableChainCondition {q : P // q ≤ p0} := by
    refine Order.hasCountableChainCondition_iff.mpr fun A hA ↦ ?_
    have hA' : Order.IsForcingAntichain (Subtype.val '' A) := by
      rw [Order.isForcingAntichain_iff]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      rw [Order.incompatible_iff]
      intro hc
      obtain ⟨r, hra, hrb⟩ := Order.compatible_iff.mp hc
      exact Order.incompatible_iff.mp
        ((Order.isForcingAntichain_iff.mp hA) ha hb (fun h ↦ hne (congrArg Subtype.val h)))
        (Order.compatible_iff.mpr ⟨⟨r, hra.trans a.2⟩, hra, hrb⟩)
    exact (mapsTo_image _ _).countable_of_injOn Subtype.val_injective.injOn
      (hccc.countable_of_isForcingAntichain hA')
  let D' : Omega1.{u} → Set {q : P // q ≤ p0} := fun α ↦ {q | q.1 ∈ D α}
  have hD' : ∀ α, Order.IsDenseSet (D' α) := by
    intro α
    rw [Order.isDenseSet_iff]
    intro q
    obtain ⟨r, hrq, hrD⟩ := hD α q.1 q.2
    exact ⟨⟨r, hrq.trans q.2⟩, hrD, hrq⟩
  obtain ⟨G, hG⟩ := Cardinal.martinsAxiom_iff.mp hMA {q : P // q ≤ p0} hcc (range D')
    (by rintro _ ⟨α, rfl⟩; exact hD' α) (mk_range_le.trans_eq ClubIso.mk_omega1)
  refine ⟨Subtype.val '' (G : Set {q : P // q ≤ p0}), ?_, fun α ↦ ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨r, hra, hrb⟩ := Order.compatible_iff.mp (Order.PFilter.compatible_of_mem ha hb)
    exact Order.compatible_iff.mpr ⟨r.1, hra, hrb⟩
  · obtain ⟨q, hqD, hqG⟩ := hG _ ⟨α, rfl⟩
    exact ⟨q.1, hqD, q, hqG, rfl⟩

/-! ### The poset -/

/-- Finite subsets of `Y` on which `κ1` and `κ2` agree, ordered by reverse inclusion. -/
@[ext] structure AgreeCond {L1 L2 : Type*} [LT L1] [LT L2] (Y : Set (Node.{u} β))
    (κ1 : Node.{u} β → L1) (κ2 : Node.{u} β → L2) : Type u where
  /-- the finite set -/
  carrier : Finset (Node.{u} β)
  subset : (carrier : Set (Node.{u} β)) ⊆ Y
  agree : ∀ s ∈ carrier, ∀ t ∈ carrier, Agree κ1 κ2 s t

namespace AgreeCond

variable {L1 L2 : Type*} [LinearOrder L1] [LinearOrder L2] {Y : Set (Node.{u} β)}
  {κ1 : Node.{u} β → L1} {κ2 : Node.{u} β → L2}

instance : Preorder (AgreeCond Y κ1 κ2) where
  le p q := q.carrier ⊆ p.carrier
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁

instance : Nonempty (AgreeCond Y κ1 κ2) :=
  ⟨⟨∅, by simp, by simp⟩⟩

theorem le_iff {p q : AgreeCond Y κ1 κ2} : q ≤ p ↔ p.carrier ⊆ q.carrier :=
  Iff.rfl

/-- The condition `{y}`. -/
def single (y : Node.{u} β) (hy : y ∈ Y) : AgreeCond Y κ1 κ2 :=
  ⟨{y}, by simpa using hy, fun s hs t ht ↦ by
    rw [Finset.mem_singleton] at hs ht
    rw [hs, ht]
    exact agree_refl κ1 κ2 y⟩

theorem mem_single (y : Node.{u} β) (hy : y ∈ Y) :
    y ∈ (single (κ1 := κ1) (κ2 := κ2) y hy).carrier :=
  Finset.mem_singleton_self y

open Classical in
/-- Two conditions are compatible if all cross pairs agree, in both orders. -/
theorem compatible_of_agree {p q : AgreeCond Y κ1 κ2}
    (h : ∀ x ∈ p.carrier, ∀ y ∈ q.carrier, Agree κ1 κ2 x y ∧ Agree κ1 κ2 y x) :
    Order.Compatible p q := by
  refine Order.compatible_iff.mpr ⟨⟨p.carrier ∪ q.carrier, ?_, fun s hs t ht ↦ ?_⟩,
    Finset.subset_union_left, Finset.subset_union_right⟩
  · rw [Finset.coe_union]
    exact union_subset p.subset q.subset
  · rcases Finset.mem_union.mp hs with hs | hs <;> rcases Finset.mem_union.mp ht with ht | ht
    · exact p.agree s hs t ht
    · exact (h s hs t ht).1
    · exact (h t ht s hs).2
    · exact q.agree s hs t ht

/-- The conditions with a node of length above `γ`. -/
def high (γ : Omega1.{u}) : Set (AgreeCond Y κ1 κ2) :=
  {q | ∃ y ∈ q.carrier, γ < y.len}

/-- If the agreement poset is c.c.c. and `Y` has nodes of arbitrarily large length, then all the
sets `high γ` are dense below one condition. -/
theorem exists_isDenseBelow_high (hY : ∀ γ, ∃ y ∈ Y, γ < y.len)
    (hccc : Order.HasCountableChainCondition (AgreeCond Y κ1 κ2)) :
    ∃ p0 : AgreeCond Y κ1 κ2, ∀ γ, Forcing.IsDenseBelow p0 (high γ) := by
  by_contra hcon
  simp only [not_exists, not_forall] at hcon
  choose x hxY hx using hY
  have h1 : ∀ ξ, ∃ γ, ∃ q ≤ single (κ1 := κ1) (κ2 := κ2) (x ξ) (hxY ξ),
      ∀ r ≤ q, ¬ ∃ y ∈ r.carrier, γ < y.len := by
    intro ξ
    obtain ⟨γ, hγ⟩ := hcon (single (x ξ) (hxY ξ))
    simp only [Forcing.IsDenseBelow, not_forall, not_exists, not_and] at hγ
    obtain ⟨q, hq, hr⟩ := hγ
    exact ⟨γ, q, hq, fun r hrq hrD ↦ hr r hrq hrD⟩
  choose γ q hq hqr using h1
  obtain ⟨g, hg⟩ := BasisN.exists_rec_omega1 γ
  have hxq : ∀ ξ, x (g ξ) ∈ (q (g ξ)).carrier := fun ξ ↦
    (hq (g ξ)) (mem_single _ (hxY (g ξ)))
  have hkey : ∀ η ξ, η < ξ → ∀ r ≤ q (g η), x (g ξ) ∉ r.carrier := fun η ξ hηξ r hr hmem ↦
    hqr (g η) r hr ⟨x (g ξ), hmem, (hg ξ η hηξ).trans (hx (g ξ))⟩
  have hinj : Function.Injective fun ξ ↦ q (g ξ) := by
    intro η ξ h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h' : x (g ξ) ∈ (q (g η)).carrier := by
        have := hxq ξ
        simp only at h
        rwa [← h] at this
      exact hkey η ξ hlt (q (g η)) le_rfl h'
    · have h' : x (g η) ∈ (q (g ξ)).carrier := by
        have := hxq η
        simp only at h
        rwa [h] at this
      exact hkey ξ η hlt (q (g ξ)) le_rfl h'
  have hanti : Order.IsForcingAntichain (range fun ξ ↦ q (g ξ)) := by
    rw [Order.isForcingAntichain_iff]
    rintro _ ⟨η, rfl⟩ _ ⟨ξ, rfl⟩ hne
    rw [Order.incompatible_iff]
    intro hc
    obtain ⟨r, hr1, hr2⟩ := Order.compatible_iff.mp hc
    have hne' : η ≠ ξ := fun h ↦ hne (by rw [h])
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · exact hkey η ξ hlt r hr1 (hr2 (hxq ξ))
    · exact hkey ξ η hlt r hr2 (hr1 (hxq η))
  have hc := hccc.countable_of_isForcingAntichain hanti
  have := hc.to_subtype
  exact Omega1.not_countable_univ (countable_univ_iff.mpr (Function.Injective.countable
    (f := fun ξ ↦ (⟨q (g ξ), mem_range_self ξ⟩ : range fun ξ ↦ q (g ξ)))
    fun a b h ↦ hinj (congrArg Subtype.val h)))

end AgreeCond

/-- **The c.c.c. case** (`MA_ℵ₁`): if the agreement poset of an uncountable subset `Y` of an
Aronszajn tree is c.c.c., then `κ1` and `κ2` agree on an uncountable `Y' ⊆ Y`. -/
theorem exists_agree_of_hasCCC {L1 L2 : Type*} [LinearOrder L1] [LinearOrder L2]
    {κ1 : Node.{u} β → L1} {κ2 : Node.{u} β → L2}
    (hMA : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) {U Y : Set (Node.{u} β)}
    (hU : IsATree U) (hYU : Y ⊆ U) (hY : ¬ Y.Countable)
    (hccc : Order.HasCountableChainCondition (AgreeCond Y κ1 κ2)) :
    ∃ Y' ⊆ Y, ¬ Y'.Countable ∧ ∀ s ∈ Y', ∀ t ∈ Y', Agree κ1 κ2 s t := by
  obtain ⟨p0, hp0⟩ :=
    AgreeCond.exists_isDenseBelow_high (BasisN.exists_len_gt_of_not_countable hU hYU hY) hccc
  obtain ⟨G, hGc, hGD⟩ := exists_compat_family_of_isDenseBelow hMA hccc p0 _ hp0
  refine ⟨{y | ∃ q ∈ G, y ∈ q.carrier}, ?_, ?_, ?_⟩
  · rintro y ⟨q, -, hy⟩
    exact q.subset hy
  · intro hc
    obtain ⟨b, hb⟩ := Omega1.exists_gt_of_countable (hc.image fun x ↦ x.len)
    obtain ⟨q, ⟨x, hx, hbx⟩, hqG⟩ := hGD b
    exact absurd (hb _ ⟨x, ⟨q, hqG, hx⟩, rfl⟩) (not_lt.mpr hbx.le)
  · rintro s ⟨q, hq, hs⟩ t ⟨q', hq', ht⟩
    obtain ⟨r, hr, hr'⟩ := Order.compatible_iff.mp (hGc q hq q' hq')
    exact r.agree s (hr hs) t (hr' ht)

end Moore2009.Orient
