/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.Souslin.Line
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.LineTree

/-!
# The tree `T_A` and Souslin suborders (Moore 2009, Fact 2.4, tree form)

J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131.

For a node `t` of `T_A` (the MR package's `lineTree ι E`), `cls ι t` is the set of points `x`
with `a_x ↾ len t = t`. These sets are convex and nonempty, they shrink along the tree order, and
two of them meet only if the nodes are comparable.

* `Moore2009.Souslin.exists_antichain_of_isCountryman`: Fact 2.4, tree form, for a Countryman
  line (via `exists_uncountable_sep`).
* `Moore2009.Souslin.not_hasSouslin_of_antichains`: the easy half of the "Equivalently" of
  Fact 2.4 for an arbitrary Aronszajn line.
-/

@[expose] public section

universe u

namespace Moore2009.Souslin

open Set TopologicalSpace Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
  Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

variable {A : Type u} [LinearOrder A] {ι : A ≃ Omega1.{u}}

/-- The convex set of points of `A` whose node passes through `t`. -/
def cls (ι : A ≃ Omega1.{u}) (t : Node.{u} Bool) : Set A := {x | lineSeq ι x t.len = t}

theorem lineSeq_eq_iff_sim {x y : A} {η : Omega1.{u}} :
    lineSeq ι x η = lineSeq ι y η ↔ Sim ι η x y := by
  refine ⟨fun h z hz1 hz2 ↦ ?_, lineSeq_eq_of_sim⟩
  by_contra hlt
  have hz : ι z < (lineSeq ι x η).len := not_le.mp hlt
  have hv := Order.EndExtensionTree.val_eq_of_le (le_of_eq h) hz
  change decide (ι.symm (ι z) < x) = decide (ι.symm (ι z) < y) at hv
  simp only [Equiv.symm_apply_apply, decide_eq_decide] at hv
  rcases le_total x y with hxy | hxy
  · rw [min_eq_left hxy] at hz1
    rw [max_eq_right hxy] at hz2
    exact absurd (hv.mpr hz2) (not_lt.mpr hz1)
  · rw [min_eq_right hxy] at hz1
    rw [max_eq_left hxy] at hz2
    exact absurd (hv.mp hz2) (not_lt.mpr hz1)

theorem sim_of_mem_cls {t : Node.{u} Bool} {x y : A} (hx : x ∈ cls ι t) (hy : y ∈ cls ι t) :
    Sim ι t.len x y :=
  lineSeq_eq_iff_sim.mp (hx.trans hy.symm)

theorem mem_cls_of_sim {t : Node.{u} Bool} {x y : A} (hx : x ∈ cls ι t)
    (h : Sim ι t.len x y) : y ∈ cls ι t :=
  (lineSeq_eq_iff_sim.mpr h).symm.trans hx

theorem mem_cls_of_le_of_le {t : Node.{u} Bool} {x y z : A} (hx : x ∈ cls ι t)
    (hz : z ∈ cls ι t) (hxy : x ≤ y) (hyz : y ≤ z) : y ∈ cls ι t :=
  mem_cls_of_sim hx ((sim_of_mem_cls hx hz).of_le_of_le hxy hyz)

theorem lineSeq_le_lineSeq (x : A) {η η' : Omega1.{u}} (h : η ≤ η') :
    lineSeq ι x η ≤ lineSeq ι x η' := by
  rw [← trunc_lineSeq ι x h]
  exact Node.trunc_le _ _

/-- Nodes whose classes meet are comparable. -/
theorem le_or_le_of_mem_cls {s t : Node.{u} Bool} {x : A} (hs : x ∈ cls ι s)
    (ht : x ∈ cls ι t) : s ≤ t ∨ t ≤ s := by
  rcases le_total s.len t.len with h | h
  · left
    rw [← show lineSeq ι x s.len = s from hs, ← show lineSeq ι x t.len = t from ht]
    exact lineSeq_le_lineSeq x h
  · right
    rw [← show lineSeq ι x s.len = s from hs, ← show lineSeq ι x t.len = t from ht]
    exact lineSeq_le_lineSeq x h

theorem cls_subset_of_le {s t : Node.{u} Bool} (h : s ≤ t) : cls ι t ⊆ cls ι s := by
  intro x hx
  change lineSeq ι x s.len = s
  rw [← trunc_lineSeq ι x (Node.len_le_of_le h), show lineSeq ι x t.len = t from hx]
  exact Node.eq_trunc_of_le h

theorem cls_nonempty {E : Set Omega1.{u}} {t : Node.{u} Bool} (ht : t ∈ lineTree ι E) :
    (cls ι t).Nonempty := by
  obtain ⟨x, η, -, rfl⟩ := ht
  exact ⟨x, rfl⟩

theorem not_le_of_disjoint {E : Set Omega1.{u}} {s t : Node.{u} Bool} (ht : t ∈ lineTree ι E)
    (h : Disjoint (cls ι s) (cls ι t)) : ¬ s ≤ t := fun hle ↦ by
  obtain ⟨x, hx⟩ := cls_nonempty ht
  exact Set.disjoint_left.mp h (cls_subset_of_le hle hx) hx

/-- A point of index below the length of `t` is the largest point of `cls t`. -/
theorem le_of_mem_cls_of_lt {t : Node.{u} Bool} {d y : A} (hd : d ∈ cls ι t)
    (hdl : ι d < t.len) (hy : y ∈ cls ι t) : y ≤ d := by
  by_contra hlt
  have := (sim_iff_of_le (not_le.mp hlt).le).mp (sim_of_mem_cls hd hy) d le_rfl (not_le.mp hlt)
  exact absurd hdl (not_lt.mpr this)

/-- A set of points with no three in increasing order is countable. -/
theorem countable_of_no_three {F : Set A} (h : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ¬ (a < b ∧ b < c)) :
    F.Countable := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact countable_empty
  have h1 : {y ∈ F | y < a}.Subsingleton := by
    rintro y ⟨hy, hya⟩ y' ⟨hy', hy'a⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h y hy y' hy' a ha ⟨hlt, hy'a⟩
    · exact h y' hy' y hy a ha ⟨hlt, hya⟩
  have h2 : {y ∈ F | a < y}.Subsingleton := by
    rintro y ⟨hy, hya⟩ y' ⟨hy', hy'a⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h a ha y hy y' hy' ⟨hya, hlt⟩
    · exact h a ha y' hy' y hy ⟨hy'a, hlt⟩
  refine ((h1.countable.union (countable_singleton a)).union h2.countable).mono fun y hy ↦ ?_
  rcases lt_trichotomy y a with hlt | rfl | hlt
  · exact Or.inl (Or.inl ⟨hy, hlt⟩)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr ⟨hy, hlt⟩

section Supply

variable {E : Set Omega1.{u}}

/-- **Supply of good pairs.** For an uncountable `X ⊆ T_A` and a countable `D ⊆ A` there are
`a < c` with `[a, c]` disjoint from `D` and a node `t ∈ X` whose class lies in `(a, c)`.

Otherwise, fix `γ` above the indices of `D`; tag each node `t ∈ X` by the `~_γ`-class of a point of
its class, by whether that `~_γ`-class has points below `cls t`, and by a point of `D ∩ cls t` if
there is one. Nodes with equal tags have meeting classes, so each tag class is a chain of `T_A`,
hence countable; there are countably many tags. -/
theorem exists_good_pair (hA : Order.IsAronszajnLine A) (hE : IsClub E)
    (hΔ : ∀ x y, x ≠ y → deltaA ι x y < nextE E (min (ι x) (ι y)))
    {X : Set (Node.{u} Bool)} (hX : X ⊆ lineTree ι E) (hXc : ¬ X.Countable)
    {D : Set A} (hD : D.Countable) :
    ∃ a c, a < c ∧ (∀ d ∈ D, d ∉ Icc a c) ∧ ∃ t ∈ X, cls ι t ⊆ Ioo a c := by
  classical
  by_contra hbad
  have bad : ∀ a c, a < c → ∀ t ∈ X, cls ι t ⊆ Ioo a c → ∃ d ∈ D, d ∈ Icc a c := by
    intro a c hac t ht hsub
    by_contra h'
    push Not at h'
    exact hbad ⟨a, c, hac, h', t, ht, hsub⟩
  have hT := isATree_lineTree hA hE hΔ
  obtain ⟨γ, hγ⟩ := Omega1.exists_gt_of_countable (hD.image ι)
  have hγ' : ∀ d ∈ D, ι d < γ := fun d hd ↦ hγ _ (mem_image_of_mem _ hd)
  have : Countable (Quotient (simSetoid ι γ)) := countable_quotient_sim hA ι γ
  have : Countable D := hD.to_subtype
  have hne : ∀ t ∈ X, (cls ι t).Nonempty := fun t ht ↦ cls_nonempty (hX ht)
  have : Nonempty A := ⟨ι.symm γ⟩
  choose! x hx using hne
  let P : Node.{u} Bool → Prop := fun t ↦ ∃ a, Sim ι γ a (x t) ∧ ∀ y ∈ cls ι t, a < y
  let tag : Node.{u} Bool → (Quotient (simSetoid ι γ) × Bool) ⊕ D := fun t ↦
    if h : ∃ d ∈ D, d ∈ cls ι t then Sum.inr ⟨h.choose, h.choose_spec.1⟩
    else Sum.inl (Quotient.mk _ (x t), decide (P t))
  -- the "final" property of nodes with points below their class
  have hfin : ∀ s ∈ X, P s → (¬ ∃ d ∈ D, d ∈ cls ι s) →
      ∀ c, Sim ι γ c (x s) → (∀ y ∈ cls ι s, y < c) → c ∈ D := by
    intro s hs ⟨a, ha, hab⟩ _ c hc hcb
    by_contra hcD
    obtain ⟨d, hd, hdI⟩ := bad a c ((hab _ (hx s hs)).trans (hcb _ (hx s hs))) s hs
      fun y hy ↦ ⟨hab y hy, hcb y hy⟩
    rcases eq_or_lt_of_le hdI.2 with rfl | hlt
    · exact hcD hd
    · have hac : Sim ι γ a c := ha.trans hc.symm
      have hdc := hac.of_le_of_le' hdI.1 hdI.2
      exact absurd ((sim_iff_of_le hdI.2).mp hdc d le_rfl hlt) (not_le.mpr (hγ' d hd))
  have key : ∀ s ∈ X, ∀ t ∈ X, tag s = tag t → (cls ι s ∩ cls ι t).Nonempty := by
    -- the symmetric core, for `x s ≤ x t`
    have core : ∀ s ∈ X, ∀ t ∈ X, x s ≤ x t → Sim ι γ (x s) (x t) →
        (¬ ∃ d ∈ D, d ∈ cls ι s) → (¬ ∃ d ∈ D, d ∈ cls ι t) → (P s ↔ P t) →
        (cls ι s ∩ cls ι t).Nonempty := by
      intro s hs t ht hle hst hDs hDt hP
      by_cases hPt : P t
      · by_cases hmem : x t ∈ cls ι s
        · exact ⟨x t, hmem, hx t ht⟩
        refine absurd ⟨x t, hfin s hs (hP.mpr hPt) hDs (x t) hst.symm fun y hy ↦ ?_, hx t ht⟩ hDt
        by_contra hy'
        exact hmem (mem_cls_of_le_of_le (hx s hs) hy hle (not_lt.mp hy'))
      · have : ¬ ∀ y ∈ cls ι t, x s < y := fun h ↦ hPt ⟨x s, hst, h⟩
        push Not at this
        obtain ⟨y, hy, hys⟩ := this
        exact ⟨x s, hx s hs, mem_cls_of_le_of_le hy (hx t ht) hys hle⟩
    intro s hs t ht htag
    have eT : ∀ {r}, (h : ∃ d ∈ D, d ∈ cls ι r) →
        tag r = Sum.inr ⟨h.choose, h.choose_spec.1⟩ := fun h ↦ dite_eq_left h
    have eF : ∀ {r}, (¬ ∃ d ∈ D, d ∈ cls ι r) →
        tag r = Sum.inl (Quotient.mk _ (x r), decide (P r)) := fun h ↦ dite_eq_right h
    by_cases hDs : ∃ d ∈ D, d ∈ cls ι s
    · by_cases hDt : ∃ d ∈ D, d ∈ cls ι t
      · rw [eT hDs, eT hDt] at htag
        simp only [Sum.inr.injEq, Subtype.mk.injEq] at htag
        exact ⟨_, hDs.choose_spec.2, htag ▸ hDt.choose_spec.2⟩
      · rw [eT hDs, eF hDt] at htag
        simp at htag
    · by_cases hDt : ∃ d ∈ D, d ∈ cls ι t
      · rw [eF hDs, eT hDt] at htag
        simp at htag
      · rw [eF hDs, eF hDt] at htag
        simp only [Sum.inl.injEq, Prod.mk.injEq, decide_eq_decide] at htag
        have hst : Sim ι γ (x s) (x t) := simSetoid_r.mp (Quotient.exact htag.1)
        rcases le_total (x s) (x t) with hle | hle
        · exact core s hs t ht hle hst hDs hDt htag.2
        · rw [inter_comm]
          exact core t ht s hs hle hst.symm hDt hDs htag.2.symm
  refine hXc ((countable_iUnion fun τ ↦ (?_ : {s | s ∈ X ∧ tag s = τ}.Countable)).mono
    fun t ht ↦ mem_iUnion.mpr ⟨tag t, show t ∈ {s | s ∈ X ∧ tag s = tag t} from ⟨ht, rfl⟩⟩)
  refine hT.countable_of_isChain _ (fun t ht ↦ hX ht.1) fun s hs t ht hst ↦ ?_
  obtain ⟨z, hzs, hzt⟩ := key s hs.1 t ht.1 (hs.2.trans ht.2.symm)
  exact le_or_le_of_mem_cls hzs hzt

end Supply

/-- **Fact 2.4, tree form** (ZFC): for a Countryman line `C`, every uncountable `X ⊆ T_C`
contains an uncountable antichain. -/
theorem exists_antichain_of_isCountryman (hC : IsCountryman A) {E : Set Omega1.{u}}
    (hE : IsClub E) (hΔ : ∀ x y, x ≠ y → deltaA ι x y < nextE E (min (ι x) (ι y)))
    {X : Set (Node.{u} Bool)} (hX : X ⊆ lineTree ι E) (hXc : ¬ X.Countable) :
    ∃ X₀ ⊆ X, ¬ X₀.Countable ∧ IsAntichain (· ≤ ·) X₀ := by
  obtain ⟨M, hMG, hMc, hMsep⟩ := exists_uncountable_sep hC
    {p : A × A | p.1 < p.2 ∧ ∃ t ∈ X, cls ι t ⊆ Ioo p.1 p.2} (fun p hp ↦ hp.1) fun D hD ↦ by
      obtain ⟨a, c, hac, hD', t, ht, hsub⟩ :=
        exists_good_pair hC.isAronszajnLine hE hΔ hX hXc hD
      exact ⟨(a, c), ⟨hac, t, ht, hsub⟩, hD'⟩
  have hex : ∀ p ∈ M, ∃ t ∈ X, cls ι t ⊆ Ioo p.1 p.2 := fun p hp ↦ (hMG hp).2
  choose! u hu using hex
  have hdisj : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint (cls ι (u p)) (cls ι (u q)) := by
    intro p hp q hq hpq
    refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    have h1 := (hu p hp).2 hz1
    have h2 := (hu q hq).2 hz2
    rcases hMsep hp hq hpq with h | h
    · exact (h1.2.trans (h.trans h2.1)).false
    · exact (h2.2.trans (h.trans h1.1)).false
  have hinj : InjOn u M := by
    intro p hp q hq heq
    by_contra hpq
    obtain ⟨z, hz⟩ := cls_nonempty (hX (hu p hp).1)
    exact Set.disjoint_left.mp (hdisj p hp q hq hpq) hz (heq ▸ hz)
  refine ⟨u '' M, ?_, fun hc ↦ hMc (countable_of_injective_of_countable_image hinj hc), ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hu p hp).1
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne hle
    have hpq : p ≠ q := fun h ↦ hne (h ▸ rfl)
    exact not_le_of_disjoint (hX (hu q hq).1) (hdisj p hp q hq hpq) hle

/-- **Fact 2.4, "Equivalently", easy half** (ZFC): if every uncountable subset of `T_A` contains an
uncountable antichain, then no suborder of `A` is a Souslin line.

The nodes `t` whose class contains three points `a < b < c` of a Souslin suborder `S` form an
uncountable subset of `T_A` (otherwise, above a level `γ`, each `~_γ`-class meets `S` in at most
two points). An uncountable antichain of such nodes gives uncountably many disjoint nonempty open
intervals of `S`. -/
theorem not_isSuslinLine_of_antichains (hA : Order.IsAronszajnLine A) {E : Set Omega1.{u}}
    (hE : IsClub E)
    (h : ∀ X ⊆ lineTree ι E, ¬ X.Countable → ∃ X₀ ⊆ X, ¬ X₀.Countable ∧ IsAntichain (· ≤ ·) X₀)
    (S : Set A) [TopologicalSpace S] (hS : IsSuslinLine S) : False := by
  have := hS.orderTopology
  set X : Set (Node.{u} Bool) := {t | t ∈ lineTree ι E ∧ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
    a < b ∧ b < c ∧ a ∈ cls ι t ∧ c ∈ cls ι t} with hXdef
  have hXc : ¬ X.Countable := by
    intro hXc
    obtain ⟨γ, hγ⟩ := Omega1.exists_gt_of_countable (hXc.image fun t ↦ t.len)
    have hF : ∀ q : Quotient (simSetoid ι γ),
        {x | x ∈ S ∧ γ ≤ ι x ∧ Quotient.mk _ x = q}.Countable := by
      intro q
      refine countable_of_no_three fun a ha b hb c hc ⟨hab, hbc⟩ ↦ ?_
      have hac : Sim ι γ a c := simSetoid_r.mp (Quotient.exact (ha.2.2.trans hc.2.2.symm))
      have hmem : lineSeq ι a γ ∈ X := by
        refine ⟨lineSeq_mem_lineTree (ha.2.1.trans (lt_nextE hE.isCofinal _).le), a, ha.1, b, hb.1,
          c, hc.1, hab, hbc, rfl, ?_⟩
        exact (lineSeq_eq_iff_sim.mpr hac).symm
      exact (hγ _ (mem_image_of_mem _ hmem)).false
    have : Countable (Quotient (simSetoid ι γ)) := countable_quotient_sim hA ι γ
    have hSc : S.Countable := by
      refine ((((Omega1.countable_Iio γ).preimage ι.injective)).union
        (countable_iUnion hF)).mono fun x hx ↦ ?_
      by_cases hxγ : ι x < γ
      · exact Or.inl hxγ
      · exact Or.inr (mem_iUnion.mpr ⟨_, hx, not_lt.mp hxγ, rfl⟩)
    have := hS.uncountable
    exact not_countable hSc.to_subtype
  obtain ⟨X₀, hX₀X, hX₀c, hX₀a⟩ := h X (fun t ht ↦ ht.1) hXc
  have hex : ∀ t ∈ X₀, ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
      a < b ∧ b < c ∧ a ∈ cls ι t ∧ c ∈ cls ι t := fun t ht ↦ (hX₀X ht).2
  have : Nonempty A := by
    have := hA.1
    infer_instance
  choose! a ha b hb c hc hab hbc hat hct using hex
  -- distinct nodes of `X₀` have disjoint classes
  have hdisj : ∀ s ∈ X₀, ∀ t ∈ X₀, s ≠ t → ∀ z, z ∈ cls ι s → z ∉ cls ι t := by
    intro s hs t ht hst z hzs hzt
    rcases le_or_le_of_mem_cls hzs hzt with hle | hle
    · exact hX₀a hs ht hst hle
    · exact hX₀a ht hs hst.symm hle
  let f : X₀ → S × S := fun t ↦ (⟨a t, ha t t.2⟩, ⟨c t, hc t t.2⟩)
  have hfinj : Function.Injective f := by
    intro s t hst
    by_contra hne
    have h1 : a s = a t := congrArg (fun p : S × S ↦ (p.1 : A)) hst
    exact hdisj s s.2 t t.2 (fun h ↦ hne (Subtype.ext h)) (a s) (hat s s.2) (h1 ▸ hat t t.2)
  have hM : ∀ p ∈ range f, ∃ m, p.1 < m ∧ m < p.2 := by
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨b t, hb t t.2⟩, hab t t.2, hbc t t.2⟩
  have hsep : (range f).Pairwise Sep := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hne
    have hst : (s : Node.{u} Bool) ≠ t := fun h ↦ hne (by rw [Subtype.ext h])
    by_contra hn
    simp only [Sep, not_or, not_lt, f, Subtype.mk_le_mk] at hn
    refine hdisj s s.2 t t.2 hst (max (a s) (a t)) ?_ ?_
    · exact mem_cls_of_le_of_le (hat s s.2) (hct s s.2) (le_max_left _ _)
        (max_le ((hab s s.2).trans (hbc s s.2)).le hn.1)
    · exact mem_cls_of_le_of_le (hat t t.2) (hct t t.2) (le_max_right _ _)
        (max_le hn.2 ((hab t t.2).trans (hbc t t.2)).le)
  have hMc := countable_of_pairwise_sep hS.hasSuslinProperty (OrderIso.refl S).toOrderEmbedding
    hM hsep
  have : Countable (range f) := hMc.to_subtype
  have : Countable X₀ := Function.Injective.countable (f := Set.rangeFactorization f)
    (Set.rangeFactorization_injective.mpr hfinj)
  exact hX₀c (countable_coe_iff.mp this)

end Moore2009.Souslin
