/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.Lemma34.Defs
public import Moore2009.Lemma34.Antichain
import Mathlib.Data.Finset.Sort

/-!
# Moore 2009, proof of Lemma 3.4: refining a disjoint sequence to standard form

`exists_isStandardForm_of_respects`: a disjoint `ω₁`-sequence of elements of `Q₀` which all respect
a club `E` has an uncountable subsequence, indexed by a subset of `E`, in standard form. The steps
(Moore's "routine arguments"):

1. Fodor's lemma on the stationary set `E`: the largest splitting level inside `q_ξ` which is
   below `ξ` is constant, `γ₀`, on a stationary set; put `γ = γ₀ + 1`. Because `q_ξ` respects
   `ξ ∈ E`, small splitting levels are small on both sides (item (2)).
2. Pigeonhole: the size `|q_ξ| = n` is constant (item (1)).
3. Thinning (`exists_thin`) by the countably-to-one map "least index mentioned": item (4).
4. Pigeonhole on the countably many `~_{γ+1}`-classes of the `2n` coordinates: lower bounds of
   item (3).
5. `exists_deltaA_lt_of_embedding` (Fact 2.4 for `C`, and for `A` through (H)), once per
   coordinate: upper bounds of item (3).

Without the respect hypothesis the C-side of item (2) can fail for every uncountable `Γ` (take
`q_ξ = {(a_ξ, c_ξ), (a'_ξ, c'_ξ)}` with `Δ_A(a_ξ, a'_ξ)` bounded and `Δ_C(c_ξ, c'_ξ) ≥ ξ`); Moore
only applies standard form to sequences respecting a club.
-/

@[expose] public section

universe u

namespace Moore2009

open Set Order
open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

/-- **Iterated thinning**: finitely many hereditary properties, each of which can be achieved on
an uncountable subset of any uncountable subset of `S₀`, hold simultaneously on an uncountable
subset of `S₀`. -/
theorem exists_forall_of_hereditary {ι : Type*} [Finite ι] (P : ι → Set Omega1.{u} → Prop)
    {S₀ : Set Omega1.{u}} (hS₀ : ¬ S₀.Countable)
    (hmono : ∀ i S S', P i S → S' ⊆ S → P i S')
    (hstep : ∀ i S, S ⊆ S₀ → ¬ S.Countable → ∃ S' ⊆ S, ¬ S'.Countable ∧ P i S') :
    ∃ S' ⊆ S₀, ¬ S'.Countable ∧ ∀ i, P i S' := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ J : Finset ι, ∃ S' ⊆ S₀, ¬ S'.Countable ∧ ∀ i ∈ J, P i S' by
    obtain ⟨S', h1, h2, h3⟩ := h Finset.univ
    exact ⟨S', h1, h2, fun i ↦ h3 i (Finset.mem_univ i)⟩
  intro J
  induction J using Finset.induction_on with
  | empty => exact ⟨S₀, subset_rfl, hS₀, by simp⟩
  | insert j J _ ih =>
    obtain ⟨S1, hS1, hS1c, hP⟩ := ih
    obtain ⟨S2, hS2, hS2c, hP2⟩ := hstep j S1 hS1 hS1c
    refine ⟨S2, hS2.trans hS1, hS2c, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hP2
    · exact hmono i S1 S2 (hP i hi) hS2

variable {A C : Type u} [LinearOrder A] [LinearOrder C]

/-- The graph of a finite order preserving map, enumerated in the increasing order of its domain
(Moore's `ξ_i`, `q_ξ(ξ_i)`). -/
theorem exists_enum {s : Finset (A × C)} (hO : OrderCond s) :
    ∃ f : Fin s.card → A × C, (∀ i, f i ∈ s) ∧ (∀ p ∈ s, ∃ i, f i = p) ∧
      StrictMono fun i ↦ (f i).1 := by
  classical
  have hcard : (s.image Prod.fst).card = s.card := by
    refine Finset.card_image_of_injOn fun p hp p' hp' h ↦ ?_
    by_contra hne
    exact hO.fst_ne hp hp' hne h
  set e := (s.image Prod.fst).orderEmbOfFin hcard with he
  have hmem : ∀ i, ∃ p ∈ s, p.1 = e i := fun i ↦ by
    have := Finset.orderEmbOfFin_mem (s.image Prod.fst) hcard i
    obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp this
    exact ⟨p, hp, hpe⟩
  choose f hf hfe using hmem
  refine ⟨f, hf, fun p hp ↦ ?_, fun i j hij ↦ ?_⟩
  · have hp1 : p.1 ∈ (s.image Prod.fst : Set A) := Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ hp)
    rw [← Finset.range_orderEmbOfFin _ hcard] at hp1
    obtain ⟨i, hi⟩ := hp1
    refine ⟨i, Prod.ext ((hfe i).trans hi) ?_⟩
    exact hO.eq_of_eq (hf i) hp ((hfe i).trans hi)
  · change (f i).1 < (f j).1
    rw [hfe i, hfe j]
    exact e.strictMono hij

omit [LinearOrder A] [LinearOrder C] in
/-- In a disjoint sequence, the terms mentioning a point of index `≤ β` are countably many. -/
theorem countable_setOf_mentions (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u})
    {q : Omega1.{u} → Finset (A × C)} (hdisj : IsDisjointSeq q) (β : Omega1.{u}) :
    {η | ∃ p ∈ q η, ιA p.1 ≤ β ∨ ιC p.2 ≤ β}.Countable := by
  have hsubA : ∀ a : A, {η | ∃ p ∈ q η, p.1 = a}.Subsingleton := by
    rintro a η ⟨p, hp, rfl⟩ η' ⟨p', hp', hpp⟩
    by_contra hne
    exact (hdisj η η' hne p hp p' hp').1 hpp.symm
  have hsubC : ∀ c : C, {η | ∃ p ∈ q η, p.2 = c}.Subsingleton := by
    rintro c η ⟨p, hp, rfl⟩ η' ⟨p', hp', hpp⟩
    by_contra hne
    exact (hdisj η η' hne p hp p' hp').2 hpp.symm
  refine ((((Omega1.countable_Iic β).preimage ιA.injective).biUnion
    fun a _ ↦ (hsubA a).countable).union
    (((Omega1.countable_Iic β).preimage ιC.injective).biUnion
    fun c _ ↦ (hsubC c).countable)).mono ?_
  rintro η ⟨p, hp, h | h⟩
  · exact Or.inl (mem_biUnion (x := p.1) h ⟨p, hp, rfl⟩)
  · exact Or.inr (mem_biUnion (x := p.2) h ⟨p, hp, rfl⟩)

/-- **Standard form** (the refinement claim in the proof of Lemma 3.4, Moore 2009; uses (H) and
Fact 2.4): a disjoint `ω₁`-sequence of elements of `Q₀` which all respect a club `E` has an
uncountable subsequence, indexed by a subset of `E`, in standard form. -/
theorem exists_isStandardForm_of_respects (hA : Order.IsAronszajnLine A) (hC : IsCountryman C)
    (hH : HypH A C) (ιA : A ≃ Omega1.{u}) (ιC : C ≃ Omega1.{u})
    (q : Omega1.{u} → Finset (A × C)) (hq : ∀ ξ, OrderCond (q ξ)) (hdisj : IsDisjointSeq q)
    {E : Set Omega1.{u}} (hE : IsClub E) (hqE : ∀ ξ, ∀ ε ∈ E, Respects ιA ιC (q ξ) ε) :
    ∃ (Γ : Set Omega1.{u}) (n : ℕ) (γ : Omega1.{u}) (pt : Omega1.{u} → Fin n → A × C),
      ¬ Γ.Countable ∧ Γ ⊆ E ∧ IsStandardForm ιA ιC q Γ n γ pt := by
  classical
  have hC' : Order.IsAronszajnLine C := hC.isAronszajnLine
  -- Step 1: Fodor's lemma
  set E' := E ∩ closurePoints (∅ : Set (Omega1.{u} → Omega1.{u})) with hE'def
  have hE' : IsClub E' := Omega1.isClub_inter hE (isClub_closurePoints countable_empty)
  let Λ : Omega1.{u} → Set Omega1.{u} := fun ξ ↦ {l | ∃ p ∈ q ξ, ∃ p' ∈ q ξ, p.1 ≠ p'.1 ∧
    (l = deltaA ιA p.1 p'.1 ∨ l = deltaA ιC p.2 p'.2)}
  have hΛfin : ∀ ξ, (Λ ξ).Finite := fun ξ ↦ by
    refine ((((q ξ) ×ˢ (q ξ)).finite_toSet.image (fun pp ↦ deltaA ιA pp.1.1 pp.2.1)).union
      (((q ξ) ×ˢ (q ξ)).finite_toSet.image (fun pp ↦ deltaA ιC pp.1.2 pp.2.2))).subset ?_
    rintro _ ⟨p, hp, p', hp', -, rfl | rfl⟩
    · exact Or.inl ⟨(p, p'), by simp [hp, hp'], rfl⟩
    · exact Or.inr ⟨(p, p'), by simp [hp, hp'], rfl⟩
  let g : Omega1.{u} → Omega1.{u} := fun ν ↦ sSup (Λ ν ∩ Iio ν)
  have hbdd : ∀ ν, BddAbove (Λ ν ∩ Iio ν) := fun ν ↦ ⟨ν, fun _ h ↦ h.2.le⟩
  have hg : ∀ ν ∈ E', g ν < ν := fun ν hν ↦ by
    by_cases hne : (Λ ν ∩ Iio ν).Nonempty
    · exact (hne.csSup_mem ((hΛfin ν).inter_of_left _)).2
    · rw [not_nonempty_iff_eq_empty] at hne
      change sSup (Λ ν ∩ Iio ν) < ν
      rw [hne, csSup_empty]
      exact bot_lt_iff_ne_bot.mpr fun h ↦ hν.2.1 (h ▸ isMin_bot)
  obtain ⟨γ0, hS0⟩ := exists_isStationary_preimage_singleton Omega1.cof_ne_aleph0
    (hE'.isStationary Omega1.cof_ne_aleph0) hg
  set γ : Omega1.{u} := succ γ0 with hγ
  set S1 := {ξ | ξ ∈ E' ∩ g ⁻¹' {γ0} ∧ γ < ξ} with hS1def
  have hS1 : ¬ S1.Countable :=
    exists_mem_gt_of_not_countable' (not_countable_of_isStationary hS0) γ
  have h2 : ∀ ξ ∈ S1, ∀ p ∈ q ξ, ∀ p' ∈ q ξ, p.1 ≠ p'.1 → deltaA ιA p.1 p'.1 < ξ →
      deltaA ιA p.1 p'.1 < γ ∧ deltaA ιC p.2 p'.2 < γ := by
    intro ξ hξ p hp p' hp' hne hlt
    have hgξ : g ξ = γ0 := hξ.1.2
    have hD : deltaA ιC p.2 p'.2 < ξ := ((hqE ξ ξ hξ.1.1.1).2 p hp p' hp' hne).mp hlt
    have h1 : deltaA ιA p.1 p'.1 ≤ g ξ :=
      le_csSup (hbdd ξ) ⟨⟨p, hp, p', hp', hne, Or.inl rfl⟩, hlt⟩
    have h1' : deltaA ιC p.2 p'.2 ≤ g ξ :=
      le_csSup (hbdd ξ) ⟨⟨p, hp, p', hp', hne, Or.inr rfl⟩, hD⟩
    rw [hgξ] at h1 h1'
    exact ⟨h1.trans_lt (lt_succ γ0), h1'.trans_lt (lt_succ γ0)⟩
  -- Step 2: uniform size
  obtain ⟨n, hS2c⟩ := exists_not_countable_fiber hS1 (fun ξ ↦ (q ξ).card) (Set.to_countable _)
  set S2 := {ξ | ξ ∈ S1 ∧ (q ξ).card = n} with hS2def
  have := hC.1
  have : Nonempty C := inferInstance
  have := hA.1
  have : Nonempty A := inferInstance
  have henum : ∀ ξ, ∃ f : Fin n → A × C, (q ξ).card = n →
      (∀ i, f i ∈ q ξ) ∧ (∀ p ∈ q ξ, ∃ i, f i = p) ∧ StrictMono fun i ↦ (f i).1 := by
    intro ξ
    by_cases h : (q ξ).card = n
    · obtain ⟨f, h1, h2, h3⟩ := exists_enum (hq ξ)
      refine ⟨fun i ↦ f (Fin.cast h.symm i), fun _ ↦ ⟨fun i ↦ h1 _, fun p hp ↦ ?_, ?_⟩⟩
      · obtain ⟨i, hi⟩ := h2 p hp
        exact ⟨Fin.cast h i, by simp [hi]⟩
      · exact h3.comp (Fin.castOrderIso h.symm).strictMono
    · exact ⟨fun _ ↦ Classical.arbitrary _, fun h' ↦ absurd h' h⟩
  choose pt hpt using henum
  have hptmem : ∀ ξ ∈ S2, ∀ i, pt ξ i ∈ q ξ := fun ξ hξ ↦ (hpt ξ hξ.2).1
  have hS1S : ∀ ξ ∈ S2, ξ ∈ S1 := fun ξ hξ ↦ hξ.1
  -- coordinates are injective (disjointness)
  have hinjA : ∀ i, InjOn (fun ξ ↦ (pt ξ i).1) S2 := fun i ξ hξ η hη h ↦ by
    by_contra hne
    exact (hdisj ξ η hne _ (hptmem ξ hξ i) _ (hptmem η hη i)).1 h
  have hinjC : ∀ i, InjOn (fun ξ ↦ (pt ξ i).2) S2 := fun i ξ hξ η hη h ↦ by
    by_contra hne
    exact (hdisj ξ η hne _ (hptmem ξ hξ i) _ (hptmem η hη i)).2 h
  -- Step 3: item (4)
  choose hi hhi using fun ξ ↦
    ((q ξ).finite_toSet.image fun p ↦ max (ιA p.1) (ιC p.2)).bddAbove
  choose F hF using fun β ↦ Omega1.exists_gt_of_countable (countable_setOf_mentions ιA ιC hdisj β)
  obtain ⟨S3, hS3, hS3c, hthin⟩ := exists_thin hS2c (fun ξ ↦ F (hi ξ))
  have hinc : ∀ ξ ∈ S3, ∀ η ∈ S3, ξ < η → ∀ p ∈ q ξ, ∀ p' ∈ q η,
      max (ιA p.1) (ιC p.2) < min (ιA p'.1) (ιC p'.2) := by
    intro ξ hξ η hη hξη p hp p' hp'
    have hle : max (ιA p.1) (ιC p.2) ≤ hi ξ := hhi ξ ⟨p, hp, rfl⟩
    have hnot : η ∉ {η | ∃ p ∈ q η, ιA p.1 ≤ hi ξ ∨ ιC p.2 ≤ hi ξ} := fun h ↦
      absurd (hF _ η h) (not_lt.mpr (hthin ξ hξ η hη hξη).le)
    simp only [mem_ofPred_eq, not_exists, not_and, not_or, not_le] at hnot
    obtain ⟨h1, h2⟩ := hnot p' hp'
    exact lt_min (hle.trans_lt h1) (hle.trans_lt h2)
  -- Step 4: lower bounds of item (3)
  have := countable_quotient_sim hA ιA (succ γ)
  have := countable_quotient_sim hC' ιC (succ γ)
  let τ : Omega1.{u} → (Fin n → Quotient (simSetoid ιA (succ γ)) ×
      Quotient (simSetoid ιC (succ γ))) :=
    fun ξ i ↦ (Quotient.mk _ (pt ξ i).1, Quotient.mk _ (pt ξ i).2)
  obtain ⟨τ0, hS4c⟩ := exists_not_countable_fiber hS3c τ (Set.to_countable _)
  set S4 := {ξ | ξ ∈ S3 ∧ τ ξ = τ0} with hS4def
  have hS42 : ∀ ξ ∈ S4, ξ ∈ S2 := fun ξ hξ ↦ hS3 hξ.1
  have hlow : ∀ ξ ∈ S4, ∀ η ∈ S4, ξ ≠ η → ∀ i,
      γ < deltaA ιA (pt ξ i).1 (pt η i).1 ∧ γ < deltaA ιC (pt ξ i).2 (pt η i).2 := by
    intro ξ hξ η hη hne i
    have hτ := congrFun (hξ.2.trans hη.2.symm) i
    obtain ⟨hn1, hn2⟩ := hdisj ξ η hne _ (hptmem ξ (hS42 ξ hξ) i) _ (hptmem η (hS42 η hη) i)
    exact ⟨succ_le_iff.mp ((le_deltaA_iff hn1).mpr (Quotient.exact (congrArg Prod.fst hτ))),
      succ_le_iff.mp ((le_deltaA_iff hn2).mpr (Quotient.exact (congrArg Prod.snd hτ)))⟩
  -- Step 5: upper bounds of item (3)
  let P : Fin n → Set Omega1.{u} → Prop := fun i S ↦ ∀ ξ ∈ S, ∀ η ∈ S, ξ < η →
    deltaA ιA (pt ξ i).1 (pt η i).1 < ξ ∧ deltaA ιC (pt ξ i).2 (pt η i).2 < ξ
  obtain ⟨S5, hS5, hS5c, hup⟩ := exists_forall_of_hereditary P hS4c
    (fun i S S' hP hS' ξ hξ η hη h ↦ hP ξ (hS' hξ) η (hS' hη) h) (by
      intro i S hSS4 hSc
      have hSS2 : S ⊆ S2 := fun ξ hξ ↦ hS42 ξ (hSS4 hξ)
      -- the `A`-side, through (H)
      set x : Omega1.{u} → A := fun ξ ↦ (pt ξ i).1 with hx
      have hxinj : InjOn x S := (hinjA i).mono hSS2
      have hX : ¬ (x '' S).Countable := fun h ↦
        hSc (MapsTo.countable_of_injOn (mapsTo_image x S) hxinj h)
      obtain ⟨e⟩ := hH _ hX
      set e' : C ↪o A := e.trans (OrderEmbedding.subtype _) with he'
      set Sx := {ξ | ξ ∈ S ∧ x ξ ∈ range e'} with hSx
      have hSxc : ¬ Sx.Countable := by
        intro h
        have hr : (range e').Countable := (h.image x).mono (by
          rintro _ ⟨c, rfl⟩
          obtain ⟨ξ, hξ, hξc⟩ := (e c).2
          exact ⟨ξ, ⟨hξ, c, hξc.symm⟩, hξc⟩)
        exact not_countable_univ (α := C) (MapsTo.countable_of_injOn (mapsTo_range e' univ)
          e'.injective.injOn hr)
      obtain ⟨S', hS', hS'c, hA'⟩ := exists_deltaA_lt_of_embedding hA ιA hC e' hSxc x
        (hxinj.mono fun ξ hξ ↦ hξ.1) fun ξ hξ ↦ hξ.2
      -- the `C`-side, with the identity embedding
      have hS'S : S' ⊆ S := fun ξ hξ ↦ (hS' hξ).1
      obtain ⟨S'', hS'', hS''c, hC''⟩ := exists_deltaA_lt_of_embedding hC' ιC hC
        (OrderIso.refl C).toOrderEmbedding hS'c (fun ξ ↦ (pt ξ i).2)
        ((hinjC i).mono (hS'S.trans hSS2)) fun ξ _ ↦ ⟨_, rfl⟩
      exact ⟨S'', hS''.trans hS'S, hS''c, fun ξ hξ η hη h ↦
        ⟨hA' ξ (hS'' hξ) η (hS'' hη) h, hC'' ξ hξ η hη h⟩⟩)
  have hS54 : ∀ ξ ∈ S5, ξ ∈ S4 := fun ξ hξ ↦ hS5 hξ
  have hS52 : ∀ ξ ∈ S5, ξ ∈ S2 := fun ξ hξ ↦ hS42 ξ (hS54 ξ hξ)
  refine ⟨S5, n, γ, pt, hS5c, fun ξ hξ ↦ (hS1S ξ (hS52 ξ hξ)).1.1.1, ?_⟩
  exact
    { enum := fun ξ hξ ↦ hpt ξ (hS52 ξ hξ).2
      lt_min := fun ξ hξ ↦ (hS1S ξ (hS52 ξ hξ)).2
      inner := fun ξ hξ i j hij hlt ↦ h2 ξ (hS1S ξ (hS52 ξ hξ)) _ (hptmem ξ (hS52 ξ hξ) i) _
        (hptmem ξ (hS52 ξ hξ) j) (((hpt ξ (hS52 ξ hξ).2).2.2).injective.ne hij) hlt
      cross := fun ξ hξ η hη hξη i ↦
        ⟨⟨(hlow ξ (hS54 ξ hξ) η (hS54 η hη) hξη.ne i).1, (hup i ξ hξ η hη hξη).1⟩,
          ⟨(hlow ξ (hS54 ξ hξ) η (hS54 η hη) hξη.ne i).2, (hup i ξ hξ η hη hξη).2⟩⟩
      increasing := fun ξ hξ η hη hξη ↦
        hinc ξ (hS54 ξ hξ).1 η (hS54 η hη).1 hξη }

end Moore2009
