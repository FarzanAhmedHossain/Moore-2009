/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.ClubIso.KeySetup
public import Moore2009.CountrymanPowers

/-!
# The non c.c.c. case: an uncountable reversing antichain

`Moore2009.Orient.exists_reversing_of_antichain`: let `κ1`, `κ2` be tree-monotone labellings of
`U ↾ E` (`U` a special Aronszajn tree, `E` a club) by Countryman lines, and `Y ⊆ U ↾ E`. If the
agreement poset `AgreeCond Y κ1 κ2` has an uncountable antichain, then there is an uncountable
antichain `Z ⊆ U ↾ E` on which `κ2` reverses `κ1`.

The argument (written for this formalization): after the separation and pressing down of
`Moore2009/ClubIso/KeySetup.lean`, each condition `q ν` (`ν ∈ S₁`) consists of a part `low ν`
below `ζ` and of nodes of length `≥ ν`; the restrictions of the latter to `ζ` form a finite
pattern `pat ν`, and each `p ∈ pat ν` determines the node `B ν p` of length `ν` (the restriction
to `ν` of any long node of `q ν` above `p`). Thinning out `S₁` (countably many values of
`low ν`, `pat ν`, of the colours of `B ν p` for a specializing map, and of the chains of finite
powers of `L1`, `L2` containing the vectors `(κ_i (B ν p))_p`), the `B ν p` are pairwise
incomparable for fixed `p` and the comparisons `κ_i (B ν p) < κ_i (B μ p)` do not depend on `p`.
If `κ1`, `κ2` agreed on one pair `B ν p`, `B μ p`, they would agree on all cross pairs of
`q ν ∪ q μ` (tree-monotonicity), so `q ν`, `q μ` would be compatible. Hence `κ2` reverses `κ1`
on `{B ν p₀ : ν ∈ Γ}`.
-/

@[expose] public section

universe u

namespace Moore2009.Orient

open Set Order
open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ

variable {β : Type}

/-! ### Patterns -/

open Classical in
/-- The nodes of `Q ν` shorter than `ν`. -/
noncomputable def lowPart (Q : Omega1.{u} → Finset (Node.{u} β)) (ν : Omega1.{u}) :
    Finset (Node.{u} β) :=
  (Q ν).filter fun s ↦ s.len < ν

open Classical in
/-- The restrictions to `ζ` of the nodes of `Q ν` of length `≥ ν`. -/
noncomputable def pat (Q : Omega1.{u} → Finset (Node.{u} β)) (ζ ν : Omega1.{u}) :
    Finset (Node.{u} β) :=
  ((Q ν).filter fun a ↦ ν ≤ a.len).image fun a ↦ a.trunc ζ

open Classical in
/-- The restriction to `ν` of a node of `Q ν` of length `≥ ν` above `p`. -/
noncomputable def Bn (Q : Omega1.{u} → Finset (Node.{u} β)) (ζ ν : Omega1.{u})
    (p : Node.{u} β) : Node.{u} β :=
  if h : ∃ a ∈ Q ν, ν ≤ a.len ∧ a.trunc ζ = p then (Classical.choose h).trunc ν else ⊥

theorem mem_lowPart {Q : Omega1.{u} → Finset (Node.{u} β)} {ν : Omega1.{u}} {s : Node.{u} β} :
    s ∈ lowPart Q ν ↔ s ∈ Q ν ∧ s.len < ν :=
  Finset.mem_filter

theorem mem_pat {Q : Omega1.{u} → Finset (Node.{u} β)} {ζ ν : Omega1.{u}} {p : Node.{u} β} :
    p ∈ pat Q ζ ν ↔ ∃ a ∈ Q ν, ν ≤ a.len ∧ a.trunc ζ = p := by
  simp only [pat, Finset.mem_image, Finset.mem_filter, and_assoc]

/-- In a chain of vectors with pairwise distinct coordinates, one coordinate decides the
comparison of all coordinates. -/
theorem forall_lt_of_isChain {ι L : Type*} [LinearOrder L] {K : Set (ι → L)}
    (hK : IsChain (· ≤ ·) K) {v w : ι → L} (hv : v ∈ K) (hw : w ∈ K) (hne : ∀ i, v i ≠ w i)
    {i : ι} (hi : v i < w i) (i' : ι) : v i' < w i' := by
  rcases hK.total hv hw with h | h
  · exact lt_of_le_of_ne (h i') (hne i')
  · exact absurd (h i) (not_le.mpr hi)

/-- The standing hypotheses of the key lemma: `Q ν` (`ν ∈ S₁`) are finite subsets of `U ↾ E` on
which the labellings agree, pairwise "incompatible", after separation and pressing down. -/
structure KeyHyp {L1 L2 : Type*} [LinearOrder L1] [LinearOrder L2] (U : Set (Node.{u} β))
    (E : Set Omega1.{u}) (κ1 : Node.{u} β → L1) (κ2 : Node.{u} β → L2)
    (Q : Omega1.{u} → Finset (Node.{u} β)) (ζ : Omega1.{u}) (S1 : Set Omega1.{u}) : Prop where
  isATree : IsATree U
  mono1 : MonoLabel (clubSet U E) κ1
  mono2 : MonoLabel (clubSet U E) κ2
  sub : ∀ ν, (Q ν : Set (Node.{u} β)) ⊆ clubSet U E
  agree : ∀ ν, ∀ s ∈ Q ν, ∀ t ∈ Q ν, Agree κ1 κ2 s t
  zeta_mem : ζ ∈ E
  mem_E : ∀ ν ∈ S1, ν ∈ E
  zeta_lt : ∀ ν ∈ S1, ζ < ν
  high : ∀ ν ∈ S1, ∃ s ∈ Q ν, ν ≤ s.len
  low : ∀ ν ∈ S1, ∀ s ∈ Q ν, s.len < ν → s.len < ζ
  inj : ∀ ν ∈ S1, ∀ a ∈ Q ν, ∀ a' ∈ Q ν, ν ≤ a.len → ν ≤ a'.len →
    a.trunc ζ = a'.trunc ζ → a.trunc ν = a'.trunc ν
  inc : ∀ ν ∈ S1, ∀ μ ∈ S1, ν ≠ μ →
    ¬ ∀ x ∈ Q ν, ∀ y ∈ Q μ, Agree κ1 κ2 x y ∧ Agree κ1 κ2 y x

namespace KeyHyp

variable {L1 L2 : Type*} [LinearOrder L1] [LinearOrder L2] {U : Set (Node.{u} β)}
  {E : Set Omega1.{u}} {κ1 : Node.{u} β → L1} {κ2 : Node.{u} β → L2}
  {Q : Omega1.{u} → Finset (Node.{u} β)} {ζ : Omega1.{u}} {S1 : Set Omega1.{u}}

theorem Bn_spec (H : KeyHyp U E κ1 κ2 Q ζ S1) {ν : Omega1.{u}} (hν : ν ∈ S1) {a : Node.{u} β}
    (ha : a ∈ Q ν) (hνa : ν ≤ a.len) : Bn Q ζ ν (a.trunc ζ) = a.trunc ν := by
  have h : ∃ a' ∈ Q ν, ν ≤ a'.len ∧ a'.trunc ζ = a.trunc ζ := ⟨a, ha, hνa, rfl⟩
  have hspec := Classical.choose_spec h
  simp only [Bn, h, ↓reduceDIte]
  exact H.inj ν hν _ hspec.1 _ ha hspec.2.1 hνa hspec.2.2

theorem Bn_mem (H : KeyHyp U E κ1 κ2 Q ζ S1) {ν : Omega1.{u}} (hν : ν ∈ S1) {p : Node.{u} β}
    (hp : p ∈ pat Q ζ ν) : Bn Q ζ ν p ∈ clubSet U E ∧ (Bn Q ζ ν p).len = ν := by
  obtain ⟨a, ha, hνa, rfl⟩ := mem_pat.mp hp
  rw [H.Bn_spec hν ha hνa]
  have haU : a ∈ U := (H.sub ν ha).1
  refine ⟨⟨H.isATree.isLowerSet (Node.trunc_le a ν) haU, ?_⟩, Node.len_trunc_of_le hνa⟩
  rw [Node.len_trunc_of_le hνa]
  exact H.mem_E ν hν

theorem pat_mem (H : KeyHyp U E κ1 κ2 Q ζ S1) {ν : Omega1.{u}} (hν : ν ∈ S1) {p : Node.{u} β}
    (hp : p ∈ pat Q ζ ν) : p ∈ clubSet U E ∧ p.len = ζ := by
  obtain ⟨a, ha, hνa, rfl⟩ := mem_pat.mp hp
  have hζa : ζ ≤ a.len := (H.zeta_lt ν hν).le.trans hνa
  have haU : a ∈ U := (H.sub ν ha).1
  refine ⟨⟨H.isATree.isLowerSet (Node.trunc_le a ζ) haU, ?_⟩, Node.len_trunc_of_le hζa⟩
  rw [Node.len_trunc_of_le hζa]
  exact H.zeta_mem

/-- **Uniformization.** An uncountable `Γ ⊆ S₁` on which the low parts and the patterns are
constant, the nodes `B ν p` are incomparable for fixed `p`, and the comparisons
`κ_i (B ν p) < κ_i (B μ p)` do not depend on `p`. -/
theorem exists_uniform {L1 L2 : Type u} [LinearOrder L1] [LinearOrder L2]
    {κ1 : Node.{u} β → L1} {κ2 : Node.{u} β → L2} (H : KeyHyp U E κ1 κ2 Q ζ S1)
    (hS1 : ¬ S1.Countable) (hL1 : IsCountryman L1) (hL2 : IsCountryman L2)
    {c : Node.{u} β → ℕ} (hc : IsSpecializing U c) :
    ∃ Γ ⊆ S1, ¬ Γ.Countable ∧ ∃ r Pt : Finset (Node.{u} β), Pt.Nonempty ∧
      (∀ ν ∈ Γ, lowPart Q ν = r) ∧ (∀ ν ∈ Γ, pat Q ζ ν = Pt) ∧
      (∀ ν ∈ Γ, ∀ μ ∈ Γ, ν ≠ μ → ∀ p ∈ Pt, IsTreeIncompatible (Bn Q ζ ν p) (Bn Q ζ μ p)) ∧
      (∀ ν ∈ Γ, ∀ μ ∈ Γ, ∀ p ∈ Pt, ∀ p' ∈ Pt,
        κ1 (Bn Q ζ ν p) < κ1 (Bn Q ζ μ p) → κ1 (Bn Q ζ ν p') < κ1 (Bn Q ζ μ p')) ∧
      (∀ ν ∈ Γ, ∀ μ ∈ Γ, ∀ p ∈ Pt, ∀ p' ∈ Pt,
        κ2 (Bn Q ζ ν p) < κ2 (Bn Q ζ μ p) → κ2 (Bn Q ζ ν p') < κ2 (Bn Q ζ μ p')) := by
  -- the low parts
  have hmaps1 : MapsTo (lowPart Q) S1
      {F : Finset (Node.{u} β) | (F : Set (Node.{u} β)) ⊆ {t ∈ U | t.len < ζ}} := by
    intro ν hν s hs
    obtain ⟨hsQ, hsν⟩ := mem_lowPart.mp hs
    exact ⟨(H.sub ν hsQ).1, H.low ν hν s hsQ hsν⟩
  obtain ⟨r, -, hΓ1⟩ := ClubIso.exists_not_countable_fiber_of_mapsTo hS1
    (ClubIso.countable_setOf_finset_subset (countable_setOf_len_lt H.isATree.countable_level ζ))
    hmaps1
  -- the patterns
  have hmaps2 : MapsTo (pat Q ζ) {ν | ν ∈ S1 ∧ lowPart Q ν = r}
      {F : Finset (Node.{u} β) | (F : Set (Node.{u} β)) ⊆ level U ζ} := by
    intro ν hν p hp
    have h := H.pat_mem hν.1 hp
    exact ⟨h.1.1, h.2⟩
  obtain ⟨Pt, -, hΓ2⟩ := ClubIso.exists_not_countable_fiber_of_mapsTo hΓ1
    (ClubIso.countable_setOf_finset_subset (H.isATree.countable_level ζ)) hmaps2
  have hPt : Pt.Nonempty := by
    obtain ⟨ν, hν⟩ := nonempty_of_not_countable hΓ2
    obtain ⟨s, hs, hνs⟩ := H.high ν hν.1.1
    refine ⟨s.trunc ζ, ?_⟩
    rw [← hν.2]
    exact mem_pat.mpr ⟨s, hs, hνs, rfl⟩
  -- the colours
  obtain ⟨col, hΓ3⟩ := ClubIso.exists_not_countable_fiber hΓ2
    (fun ν (p : ↥Pt) ↦ c (Bn Q ζ ν p.1)) (Set.to_countable _)
  -- the chains
  obtain ⟨K1, hK1c, hK1⟩ := isCountableChainUnion_of_coord hL1 (X := ↥Pt → L1) (ι := ↥Pt)
    (fun i x ↦ x i) (fun _ _ ↦ Pi.le_def)
  obtain ⟨K2, hK2c, hK2⟩ := isCountableChainUnion_of_coord hL2 (X := ↥Pt → L2) (ι := ↥Pt)
    (fun i x ↦ x i) (fun _ _ ↦ Pi.le_def)
  choose j1 hj1 using hK1c
  choose j2 hj2 using hK2c
  obtain ⟨jj, hΓ⟩ := ClubIso.exists_not_countable_fiber hΓ3
    (fun ν ↦ (j1 fun p : ↥Pt ↦ κ1 (Bn Q ζ ν p.1), j2 fun p : ↥Pt ↦ κ2 (Bn Q ζ ν p.1)))
    (Set.to_countable _)
  set Γ := {a | a ∈ {a | a ∈ {a | a ∈ {ν | ν ∈ S1 ∧ lowPart Q ν = r} ∧ pat Q ζ a = Pt} ∧
    (fun ν (p : ↥Pt) ↦ c (Bn Q ζ ν p.1)) a = col} ∧
    (fun ν ↦ (j1 fun p : ↥Pt ↦ κ1 (Bn Q ζ ν p.1), j2 fun p : ↥Pt ↦ κ2 (Bn Q ζ ν p.1))) a = jj}
    with hΓdef
  have hS : ∀ ν ∈ Γ, ν ∈ S1 := fun ν hν ↦ hν.1.1.1.1
  have hpatΓ : ∀ ν ∈ Γ, pat Q ζ ν = Pt := fun ν hν ↦ hν.1.1.2
  have hmemB : ∀ ν ∈ Γ, ∀ p ∈ Pt, Bn Q ζ ν p ∈ clubSet U E ∧ (Bn Q ζ ν p).len = ν :=
    fun ν hν p hp ↦ H.Bn_mem (hS ν hν) (by rw [hpatΓ ν hν]; exact hp)
  have hu3 : ∀ ν ∈ Γ, ∀ μ ∈ Γ, ν ≠ μ → ∀ p ∈ Pt,
      IsTreeIncompatible (Bn Q ζ ν p) (Bn Q ζ μ p) := by
    intro ν hν μ hμ hne p hp
    have mν := hmemB ν hν p hp
    have mμ := hmemB μ hμ p hp
    have hcol : c (Bn Q ζ ν p) = c (Bn Q ζ μ p) :=
      congrFun (hν.1.2.trans hμ.1.2.symm) ⟨p, hp⟩
    have hlen : (Bn Q ζ ν p).len ≠ (Bn Q ζ μ p).len := by
      rw [mν.2, mμ.2]
      exact hne
    refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
    · exact hc mν.1.1 mμ.1.1 (lt_of_le_of_ne hle fun h ↦ hlen (congrArg _ h)) hcol
    · exact hc mμ.1.1 mν.1.1 (lt_of_le_of_ne hle fun h ↦ hlen (congrArg _ h).symm) hcol.symm
  refine ⟨Γ, hS, hΓ, r, Pt, hPt, fun ν hν ↦ hν.1.1.1.2, hpatΓ, hu3, ?_, ?_⟩
  · intro ν hν μ hμ p hp p' hp' hlt
    by_cases hne : ν = μ
    · subst hne
      exact absurd hlt (lt_irrefl _)
    have heq : j1 (fun q : ↥Pt ↦ κ1 (Bn Q ζ ν q.1)) = j1 (fun q : ↥Pt ↦ κ1 (Bn Q ζ μ q.1)) :=
      congrArg Prod.fst (hν.2.trans hμ.2.symm)
    have hw := hj1 (fun q : ↥Pt ↦ κ1 (Bn Q ζ μ q.1))
    rw [← heq] at hw
    exact forall_lt_of_isChain (hK1 _) (hj1 _) hw
      (fun q ↦ H.mono1.ne (hmemB ν hν q.1 q.2).1 (hmemB μ hμ q.1 q.2).1
        (hu3 ν hν μ hμ hne q.1 q.2)) (i := ⟨p, hp⟩) hlt ⟨p', hp'⟩
  · intro ν hν μ hμ p hp p' hp' hlt
    by_cases hne : ν = μ
    · subst hne
      exact absurd hlt (lt_irrefl _)
    have heq : j2 (fun q : ↥Pt ↦ κ2 (Bn Q ζ ν q.1)) = j2 (fun q : ↥Pt ↦ κ2 (Bn Q ζ μ q.1)) :=
      congrArg Prod.snd (hν.2.trans hμ.2.symm)
    have hw := hj2 (fun q : ↥Pt ↦ κ2 (Bn Q ζ μ q.1))
    rw [← heq] at hw
    exact forall_lt_of_isChain (hK2 _) (hj2 _) hw
      (fun q ↦ H.mono2.ne (hmemB ν hν q.1 q.2).1 (hmemB μ hμ q.1 q.2).1
        (hu3 ν hν μ hμ hne q.1 q.2)) (i := ⟨p, hp⟩) hlt ⟨p', hp'⟩

/-- **Cross agreement.** If the labellings agree on the pairs `B ν p`, `B μ p`, then they agree
on all pairs of `Q ν × Q μ`. -/
theorem cross_agree (H : KeyHyp U E κ1 κ2 Q ζ S1) {ν μ : Omega1.{u}} (hν : ν ∈ S1) (hμ : μ ∈ S1)
    (hlow : lowPart Q ν = lowPart Q μ) (hpat : pat Q ζ ν = pat Q ζ μ)
    (hinc : ∀ p ∈ pat Q ζ ν, IsTreeIncompatible (Bn Q ζ ν p) (Bn Q ζ μ p))
    (hB : ∀ p ∈ pat Q ζ ν, Agree κ1 κ2 (Bn Q ζ ν p) (Bn Q ζ μ p)) :
    ∀ x ∈ Q ν, ∀ y ∈ Q μ, Agree κ1 κ2 x y := by
  intro x hx y hy
  have hxR := H.sub ν hx
  have hyR := H.sub μ hy
  by_cases hxν : x.len < ν
  · have hx' : x ∈ lowPart Q μ := by
      rw [← hlow]
      exact mem_lowPart.mpr ⟨hx, hxν⟩
    exact H.agree μ x (mem_lowPart.mp hx').1 y hy
  by_cases hyμ : y.len < μ
  · have hy' : y ∈ lowPart Q ν := by
      rw [hlow]
      exact mem_lowPart.mpr ⟨hy, hyμ⟩
    exact H.agree ν x hx y (mem_lowPart.mp hy').1
  push Not at hxν hyμ
  have hpx : x.trunc ζ ∈ pat Q ζ ν := mem_pat.mpr ⟨x, hx, hxν, rfl⟩
  have hpy : y.trunc ζ ∈ pat Q ζ ν := by
    rw [hpat]
    exact mem_pat.mpr ⟨y, hy, hyμ, rfl⟩
  have mx := H.pat_mem hν hpx
  have my := H.pat_mem hν hpy
  by_cases hpp : x.trunc ζ = y.trunc ζ
  · have hBx : Bn Q ζ ν (x.trunc ζ) = x.trunc ν := H.Bn_spec hν hx hxν
    have hBy : Bn Q ζ μ (x.trunc ζ) = y.trunc μ := by
      rw [hpp]
      exact H.Bn_spec hμ hy hyμ
    have hm1 := H.Bn_mem hν hpx
    have hm2 := H.Bn_mem hμ (by rw [← hpat]; exact hpx)
    have hle1 : Bn Q ζ ν (x.trunc ζ) ≤ x := by
      rw [hBx]
      exact Node.trunc_le x ν
    have hle2 : Bn Q ζ μ (x.trunc ζ) ≤ y := by
      rw [hBy]
      exact Node.trunc_le y μ
    exact (agree_iff_of_le H.mono1 H.mono2 hm1.1 hm2.1 hxR hyR (hinc _ hpx) hle1 hle2).mp
      (hB _ hpx)
  · have hinc' := isTreeIncompatible_of_len_eq (mx.2.trans my.2.symm) hpp
    obtain ⟨a', ha', -, hpa'⟩ := mem_pat.mp hpy
    have ha'R := H.sub ν ha'
    have hle : y.trunc ζ ≤ a' := by
      rw [← hpa']
      exact Node.trunc_le a' ζ
    have h1 := agree_iff_of_le H.mono1 H.mono2 mx.1 my.1 hxR ha'R hinc' (Node.trunc_le x ζ) hle
    have h2 := agree_iff_of_le H.mono1 H.mono2 mx.1 my.1 hxR hyR hinc' (Node.trunc_le x ζ)
      (Node.trunc_le y ζ)
    exact h2.mp (h1.mpr (H.agree ν x hx a' ha'))

/-- **Disagreement.** For distinct `ν`, `μ` with the same low part and pattern, uniform
comparisons and incomparable `B`-nodes, the labellings disagree on every pair `B ν p`, `B μ p`. -/
theorem not_agree_Bn (H : KeyHyp U E κ1 κ2 Q ζ S1) {ν μ : Omega1.{u}} (hν : ν ∈ S1)
    (hμ : μ ∈ S1) (hne : ν ≠ μ) (hlow : lowPart Q ν = lowPart Q μ)
    (hpat : pat Q ζ ν = pat Q ζ μ)
    (hinc : ∀ p ∈ pat Q ζ ν, IsTreeIncompatible (Bn Q ζ ν p) (Bn Q ζ μ p))
    (hdir1 : ∀ p ∈ pat Q ζ ν, ∀ p' ∈ pat Q ζ ν,
      κ1 (Bn Q ζ ν p) < κ1 (Bn Q ζ μ p) → κ1 (Bn Q ζ ν p') < κ1 (Bn Q ζ μ p'))
    (hdir2 : ∀ p ∈ pat Q ζ ν, ∀ p' ∈ pat Q ζ ν,
      κ2 (Bn Q ζ ν p) < κ2 (Bn Q ζ μ p) → κ2 (Bn Q ζ ν p') < κ2 (Bn Q ζ μ p'))
    {p0 : Node.{u} β} (hp0 : p0 ∈ pat Q ζ ν) :
    ¬ Agree κ1 κ2 (Bn Q ζ ν p0) (Bn Q ζ μ p0) := by
  intro hA
  have hall : ∀ p ∈ pat Q ζ ν, Agree κ1 κ2 (Bn Q ζ ν p) (Bn Q ζ μ p) := by
    intro p hp
    have e1 : κ1 (Bn Q ζ ν p) < κ1 (Bn Q ζ μ p) ↔ κ1 (Bn Q ζ ν p0) < κ1 (Bn Q ζ μ p0) :=
      ⟨hdir1 p hp p0 hp0, hdir1 p0 hp0 p hp⟩
    have e2 : κ2 (Bn Q ζ ν p) < κ2 (Bn Q ζ μ p) ↔ κ2 (Bn Q ζ ν p0) < κ2 (Bn Q ζ μ p0) :=
      ⟨hdir2 p hp p0 hp0, hdir2 p0 hp0 p hp⟩
    unfold Agree
    rw [e1, e2]
    exact hA
  have hall' : ∀ p ∈ pat Q ζ μ, Agree κ1 κ2 (Bn Q ζ μ p) (Bn Q ζ ν p) := by
    intro p hp
    have hpν : p ∈ pat Q ζ ν := by
      rw [hpat]
      exact hp
    have m1 := H.Bn_mem hν hpν
    have m2 := H.Bn_mem hμ hp
    exact (agree_comm (H.mono1.ne m1.1 m2.1 (hinc p hpν))
      (H.mono2.ne m1.1 m2.1 (hinc p hpν))).mp (hall p hpν)
  have c1 := H.cross_agree hν hμ hlow hpat hinc hall
  have c2 := H.cross_agree hμ hν hlow.symm hpat.symm
    (fun p hp ↦ (hinc p (by rw [hpat]; exact hp)).symm) hall'
  exact H.inc ν hν μ hμ hne fun x hx y hy ↦ ⟨c1 x hx y hy, c2 y hy x hx⟩

/-- **Key lemma, core form.** -/
theorem exists_reversing {L1 L2 : Type u} [LinearOrder L1] [LinearOrder L2]
    {κ1 : Node.{u} β → L1} {κ2 : Node.{u} β → L2} (H : KeyHyp U E κ1 κ2 Q ζ S1)
    (hS1 : ¬ S1.Countable) (hL1 : IsCountryman L1) (hL2 : IsCountryman L2)
    {c : Node.{u} β → ℕ} (hc : IsSpecializing U c) :
    ∃ Z ⊆ clubSet U E, ¬ Z.Countable ∧ IsAntichain (· ≤ ·) Z ∧
      ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → (κ1 z < κ1 z' ↔ κ2 z' < κ2 z) := by
  obtain ⟨Γ, hΓS, hΓ, r, Pt, hPt, hlow, hpat, hu3, hu4, hu5⟩ := H.exists_uniform hS1 hL1 hL2 hc
  obtain ⟨p0, hp0⟩ := hPt
  have hpat' : ∀ ν ∈ Γ, ∀ p, p ∈ pat Q ζ ν ↔ p ∈ Pt := fun ν hν p ↦ by rw [hpat ν hν]
  have hmem : ∀ ν ∈ Γ, Bn Q ζ ν p0 ∈ clubSet U E ∧ (Bn Q ζ ν p0).len = ν := fun ν hν ↦
    H.Bn_mem (hΓS hν) ((hpat' ν hν p0).mpr hp0)
  have hnot : ∀ ν ∈ Γ, ∀ μ ∈ Γ, ν ≠ μ → ¬ Agree κ1 κ2 (Bn Q ζ ν p0) (Bn Q ζ μ p0) := by
    intro ν hν μ hμ hne
    exact H.not_agree_Bn (hΓS hν) (hΓS hμ) hne ((hlow ν hν).trans (hlow μ hμ).symm)
      ((hpat ν hν).trans (hpat μ hμ).symm)
      (fun p hp ↦ hu3 ν hν μ hμ hne p ((hpat' ν hν p).mp hp))
      (fun p hp p' hp' ↦ hu4 ν hν μ hμ p ((hpat' ν hν p).mp hp) p' ((hpat' ν hν p').mp hp'))
      (fun p hp p' hp' ↦ hu5 ν hν μ hμ p ((hpat' ν hν p).mp hp) p' ((hpat' ν hν p').mp hp'))
      ((hpat' ν hν p0).mpr hp0)
  refine ⟨(fun ν ↦ Bn Q ζ ν p0) '' Γ, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨ν, hν, rfl⟩
    exact (hmem ν hν).1
  · intro hc'
    refine hΓ ((mapsTo_image _ _).countable_of_injOn (fun ν hν μ hμ h ↦ ?_) hc')
    have h' := congrArg (fun s : Node.{u} β ↦ s.len) h
    simp only [(hmem ν hν).2, (hmem μ hμ).2] at h'
    exact h'
  · rintro _ ⟨ν, hν, rfl⟩ _ ⟨μ, hμ, rfl⟩ hne
    have hνμ : ν ≠ μ := fun h ↦ hne (by rw [h])
    exact (hu3 ν hν μ hμ hνμ p0 hp0).1
  · rintro _ ⟨ν, hν, rfl⟩ _ ⟨μ, hμ, rfl⟩ hne
    have hνμ : ν ≠ μ := fun h ↦ hne (by rw [h])
    exact (not_agree_iff (H.mono2.ne (hmem ν hν).1 (hmem μ hμ).1
      (hu3 ν hν μ hμ hνμ p0 hp0))).mp (hnot ν hν μ hμ hνμ)

end KeyHyp

/-- **Key lemma** (the non c.c.c. case). Let `κ1`, `κ2` be tree-monotone labellings of `U ↾ E` by
Countryman lines, where `U` is an Aronszajn tree with a specializing map, and let `Y ⊆ U ↾ E`. If
the agreement poset of `Y` has an uncountable antichain, then `κ2` reverses `κ1` on an
uncountable antichain `Z ⊆ U ↾ E`. -/
theorem exists_reversing_of_antichain {L1 L2 : Type u} [LinearOrder L1] [LinearOrder L2]
    {κ1 : Node.{u} β → L1} {κ2 : Node.{u} β → L2} (hL1 : IsCountryman L1)
    (hL2 : IsCountryman L2) {U Y : Set (Node.{u} β)} (hU : IsATree U) {c : Node.{u} β → ℕ}
    (hc : IsSpecializing U c) {E : Set Omega1.{u}} (hE : IsClub E) (hYR : Y ⊆ clubSet U E)
    (h1 : MonoLabel (clubSet U E) κ1) (h2 : MonoLabel (clubSet U E) κ2)
    {𝒜 : Set (AgreeCond Y κ1 κ2)} (h𝒜 : Order.IsForcingAntichain 𝒜) (h𝒜u : ¬ 𝒜.Countable) :
    ∃ Z ⊆ clubSet U E, ¬ Z.Countable ∧ IsAntichain (· ≤ ·) Z ∧
      ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → (κ1 z < κ1 z' ↔ κ2 z' < κ2 z) := by
  obtain ⟨q, hq𝒜, hqhigh⟩ := exists_levelSep hU (hYR.trans clubSet_subset) h𝒜u
  obtain ⟨F, hF, hFE, hsep⟩ := exists_sepClub q hE
  obtain ⟨ζ, hζE, S1, hS1F, hS1, hζ, hlow, hinj⟩ :=
    exists_fodor (fun ν ↦ (q ν).carrier) hE hF hFE
  have hqne : ∀ ν ∈ S1, ∀ μ ∈ S1, ν < μ → q ν ≠ q μ := by
    intro ν hν μ hμ hlt heq
    obtain ⟨s, hs, hμs⟩ := hqhigh μ
    rw [← heq] at hs
    exact absurd (hsep ν (hS1F hν) μ (hS1F hμ) hlt s hs) (not_lt.mpr hμs)
  have hinc : ∀ ν ∈ S1, ∀ μ ∈ S1, ν ≠ μ →
      ¬ ∀ x ∈ (q ν).carrier, ∀ y ∈ (q μ).carrier, Agree κ1 κ2 x y ∧ Agree κ1 κ2 y x := by
    intro ν hν μ hμ hne hall
    have hne' : q ν ≠ q μ := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hqne ν hν μ hμ hlt
      · exact (hqne μ hμ ν hν hlt).symm
    exact Order.incompatible_iff.mp ((Order.isForcingAntichain_iff.mp h𝒜) (hq𝒜 ν) (hq𝒜 μ) hne')
      (AgreeCond.compatible_of_agree hall)
  have H : KeyHyp U E κ1 κ2 (fun ν ↦ (q ν).carrier) ζ S1 :=
    { isATree := hU
      mono1 := h1
      mono2 := h2
      sub := fun ν _ hs ↦ hYR ((q ν).subset hs)
      agree := fun ν ↦ (q ν).agree
      zeta_mem := hζE
      mem_E := fun ν hν ↦ acc_subset hE.dirSupClosed (hFE (hS1F hν))
      zeta_lt := hζ
      high := fun ν _ ↦ hqhigh ν
      low := hlow
      inj := hinj
      inc := hinc }
  exact H.exists_reversing hS1 hL1 hL2 hc

end Moore2009.Orient
