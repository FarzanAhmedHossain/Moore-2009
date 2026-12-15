/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.Souslin.Tree
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.TreeLex

/-!
# A Souslin subtree of `T_A` gives a Souslin suborder of `A` (Moore 2009, Fact 2.4)

J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131.

This is the harder half of the "Equivalently" of Fact 2.4, for an arbitrary Aronszajn line `A`.
Let `X ⊆ T_A` be uncountable without uncountable antichains.

1. Close `X` downwards and keep the nodes with uncountably many extensions (`Moore2009.Souslin.Y'`):
   a lower set, uncountable, without uncountable antichains, all of whose nodes have uncountably
   many extensions in it.
2. Every node `v` of it has two incomparable extensions; at their first difference `γ` sits the
   point `p = ι⁻¹ γ`, whose two children `a_p ↾ (γ + 1)` (left, `p` is its largest point) and the
   node on the right are both in the tree. These *splitting points* form the suborder `S`
   (`Moore2009.Souslin.splitPts`), and every class `cls v` contains one.
3. Between two splitting points `p < r` lies the class of a node of the tree
   (`exists_node_between`). Hence every nonempty open subset of `S` contains `cls u ∩ S ≠ ∅` for a
   node `u`; disjoint open sets give incomparable nodes, so `S` is ccc. A countable dense subset
   of `S` would have to meet the inside of `cls v` for a node `v` above its indices, which is
   impossible, so `S` is not separable.
-/

@[expose] public section

universe u

namespace Moore2009.Souslin

open Set TopologicalSpace Topology Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
  Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

variable {A : Type u} [LinearOrder A] {ι : A ≃ Omega1.{u}} {E : Set Omega1.{u}}

/-- Every antichain of `Z` is countable. -/
def NoAC (Z : Set (Node.{u} Bool)) : Prop := ∀ Z₀ ⊆ Z, IsAntichain (· ≤ ·) Z₀ → Z₀.Countable

/-- The downward closure of `X`. -/
def downClosure (X : Set (Node.{u} Bool)) : Set (Node.{u} Bool) := {t | ∃ x ∈ X, t ≤ x}

theorem noAC_downClosure {X : Set (Node.{u} Bool)} (hX : NoAC X) : NoAC (downClosure X) := by
  intro Z hZ hZa
  have hZ' : ∀ t ∈ Z, ∃ x, x ∈ X ∧ t ≤ x := fun t ht ↦ hZ ht
  have : Nonempty (Node.{u} Bool) := ⟨⊥⟩
  choose! g hg using hZ'
  have hinj : InjOn g Z := by
    intro s hs t ht hst
    by_contra hne
    rcases Node.le_total_of_le (hg s hs).2 (hst ▸ (hg t ht).2) with h | h
    · exact hZa hs ht hne h
    · exact hZa ht hs (Ne.symm hne) h
  refine countable_of_injective_of_countable_image hinj (hX _ ?_ ?_)
  · rintro _ ⟨s, hs, rfl⟩
    exact (hg s hs).1
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hne hle
    have hst : s ≠ t := fun h ↦ hne (h ▸ rfl)
    rcases Node.le_total_of_le ((hg s hs).2.trans hle) (hg t ht).2 with h | h
    · exact hZa hs ht hst h
    · exact hZa ht hs (Ne.symm hst) h

/-- The nodes of `Y` with uncountably many extensions in `Y`. -/
def prune (Y : Set (Node.{u} Bool)) : Set (Node.{u} Bool) :=
  {t | t ∈ Y ∧ ¬ {v | v ∈ Y ∧ t ≤ v}.Countable}

theorem prune_subset (Y : Set (Node.{u} Bool)) : prune Y ⊆ Y := fun _ h ↦ h.1

theorem isLowerSet_prune {Y : Set (Node.{u} Bool)} (hY : IsLowerSet Y) :
    IsLowerSet (prune Y) := by
  intro t s hst ht
  refine ⟨hY hst ht.1, fun hc ↦ ht.2 (hc.mono ?_)⟩
  intro v hv
  exact ⟨hv.1, hst.trans hv.2⟩

/-- Only countably many nodes of a set without uncountable antichains are pruned away. -/
theorem countable_diff_prune {Y : Set (Node.{u} Bool)} (hY : NoAC Y) : (Y \ prune Y).Countable := by
  set N := Y \ prune Y with hN
  have hNc : ∀ t ∈ N, {v | v ∈ Y ∧ t ≤ v}.Countable := fun t ht ↦ by
    by_contra h
    exact ht.2 ⟨ht.1, h⟩
  -- the minimal elements of `N`
  set M := {m | m ∈ N ∧ ∀ η < m.len, m.trunc η ∉ N} with hM
  have hMa : IsAntichain (· ≤ ·) M := by
    intro s hs t ht hst hle
    have hlt : s.len < t.len := by
      rcases eq_or_lt_of_le (Node.len_le_of_le hle) with h | h
      · exact absurd (by rw [← Node.eq_trunc_of_le hle, h, Node.trunc_of_len_le le_rfl]) hst
      · exact h
    exact ht.2 s.len hlt (by rw [Node.eq_trunc_of_le hle]; exact hs.1)
  have hMc : M.Countable := hY M (fun m hm ↦ hm.1.1) hMa
  refine (hMc.biUnion fun m hm ↦ hNc m hm.1).mono fun t ht ↦ ?_
  -- the least truncation of `t` lying in `N`
  have hne : {η | η ≤ t.len ∧ t.trunc η ∈ N}.Nonempty :=
    ⟨t.len, le_rfl, by rw [Node.trunc_of_len_le le_rfl]; exact ht⟩
  set η₀ := WellFounded.min wellFounded_lt _ hne with hη₀
  have hη₀m : η₀ ≤ t.len ∧ t.trunc η₀ ∈ N := WellFounded.min_mem wellFounded_lt _ hne
  have hlen : (t.trunc η₀).len = η₀ := Node.len_trunc_of_le hη₀m.1
  refine mem_biUnion (x := t.trunc η₀) ⟨hη₀m.2, fun η hη hmem ↦ ?_⟩ ⟨ht.1, Node.trunc_le t η₀⟩
  have hη' : η < η₀ := hlen ▸ hη
  have hle : (t.trunc η₀).trunc η ≤ t := (Node.trunc_le _ _).trans (Node.trunc_le t η₀)
  have hlen' : ((t.trunc η₀).trunc η).len = η := Node.len_trunc_of_le hη.le
  have heq : t.trunc η = (t.trunc η₀).trunc η := by
    have := Node.eq_trunc_of_le hle
    rwa [hlen'] at this
  exact WellFounded.not_lt_min wellFounded_lt {η | η ≤ t.len ∧ t.trunc η ∈ N}
    (show η ∈ {η | η ≤ t.len ∧ t.trunc η ∈ N} from ⟨hη'.le.trans hη₀m.1, heq ▸ hmem⟩) hη'

theorem not_countable_cone_prune {Y : Set (Node.{u} Bool)} (hY : NoAC Y) {v : Node.{u} Bool}
    (hv : v ∈ prune Y) : ¬ {w | w ∈ prune Y ∧ v ≤ w}.Countable := fun hc ↦
  hv.2 ((hc.union (countable_diff_prune hY)).mono fun w hw ↦ by
    by_cases hw' : w ∈ prune Y
    · exact Or.inl ⟨hw', hw.2⟩
    · exact Or.inr ⟨hw.1, hw'⟩)

/-! ### Splitting points -/

/-- The entries of a node are read off any point of its class. -/
theorem val_eq_decide {t : Node.{u} Bool} {x : A} (hx : x ∈ cls ι t) {i : Omega1.{u}}
    (hi : i < t.len) : t.val ⟨i, hi⟩ = decide (ι.symm i < x) :=
  Order.EndExtensionTree.val_eq_of_le (le_of_eq hx.symm) hi

/-- The splitting points of `Y`: points `p` such that both children of the node `a_p ↾ ‖p‖`
(the left one `a_p ↾ (‖p‖ + 1)`, whose largest point is `p`, and a right one, through a point
`x > p` with `x ~_{‖p‖} p`) lie in `Y`. -/
def splitPts (ι : A ≃ Omega1.{u}) (Y : Set (Node.{u} Bool)) : Set A :=
  {p | lineSeq ι p (Order.succ (ι p)) ∈ Y ∧
    ∃ x, p < x ∧ Sim ι (ι p) p x ∧ lineSeq ι x (Order.succ (ι p)) ∈ Y}

/-- The first difference of two nodes of a lower set `Y` is a splitting point of `Y`. -/
theorem exists_splitPt {Y : Set (Node.{u} Bool)} (hY : IsLowerSet Y) {s t v : Node.{u} Bool}
    (hs : s ∈ Y) (ht : t ∈ Y) (hsT : s ∈ lineTree ι E) (htT : t ∈ lineTree ι E) (hvs : v ≤ s)
    (hvt : v ≤ t) (h : Order.EndExtensionLex.FirstDiffLt s t) :
    ∃ p ∈ splitPts ι Y, p ∈ cls ι v ∧ v.len ≤ ι p := by
  obtain ⟨γ, hγs, hγt, hag, hlt⟩ := h
  have hlen : v.len ≤ γ := by
    by_contra hγv
    have e1 := Order.EndExtensionTree.val_eq_of_le hvs (not_le.mp hγv)
    have e2 := Order.EndExtensionTree.val_eq_of_le hvt (not_le.mp hγv)
    exact hlt.ne (e1.symm.trans e2)
  obtain ⟨x0, hx0⟩ := cls_nonempty hsT
  obtain ⟨x1, hx1⟩ := cls_nonempty htT
  set p := ι.symm γ with hp
  have hιp : ι p = γ := ι.apply_symm_apply γ
  rw [val_eq_decide hx0 hγs, val_eq_decide hx1 hγt, ← hp] at hlt
  have hx0p : x0 ≤ p ∧ p < x1 := by
    revert hlt
    by_cases h0 : p < x0 <;> by_cases h1 : p < x1 <;> simp [h0, h1, ← not_lt, Bool.lt_iff]
  obtain ⟨hx0p, hpx1⟩ := hx0p
  have h01 : Sim ι γ x0 x1 := by
    refine lineSeq_eq_iff_sim.mp (Order.EndExtensionTree.ext rfl fun i hi ↦ ?_)
    change decide (ι.symm i < x0) = decide (ι.symm i < x1)
    rw [← val_eq_decide hx0 (hi.trans hγs), ← val_eq_decide hx1 (hi.trans hγt)]
    exact hag i hi
  have hS0p : Sim ι γ x0 p := h01.of_le_of_le hx0p hpx1.le
  have hSp1 : Sim ι γ p x1 := h01.of_le_of_le' hx0p hpx1.le
  have hsucc : Sim ι (Order.succ γ) x0 p := by
    refine (sim_iff_of_le hx0p).mpr fun z hz1 hz2 ↦ Order.succ_le_of_lt ?_
    refine lt_of_le_of_ne ((sim_iff_of_le hx0p).mp hS0p z hz1 hz2) fun h ↦ hz2.ne ?_
    rw [hp, h, Equiv.symm_apply_apply]
  refine ⟨p, ⟨?_, x1, hpx1, hιp ▸ hSp1, ?_⟩, ?_, hιp ▸ hlen⟩
  · rw [hιp, ← lineSeq_eq_iff_sim.mpr hsucc]
    refine hY ?_ hs
    rw [← show lineSeq ι x0 s.len = s from hx0]
    exact lineSeq_le_lineSeq x0 (Order.succ_le_of_lt hγs)
  · rw [hιp]
    refine hY ?_ ht
    rw [← show lineSeq ι x1 t.len = t from hx1]
    exact lineSeq_le_lineSeq x1 (Order.succ_le_of_lt hγt)
  · exact mem_cls_of_sim (cls_subset_of_le hvs hx0) (hS0p.mono hlen)

section Pruned

variable {Y : Set (Node.{u} Bool)}

/-- Every node of the pruned tree has a splitting point of the pruned tree in its class, of
index at least its length. -/
theorem exists_splitPt_of_mem_prune (hT : IsATree (lineTree ι E)) (hYT : Y ⊆ lineTree ι E)
    (hYl : IsLowerSet Y) (hY : NoAC Y) {v : Node.{u} Bool} (hv : v ∈ prune Y) :
    ∃ p ∈ splitPts ι (prune Y), p ∈ cls ι v ∧ v.len ≤ ι p := by
  have hcone := not_countable_cone_prune hY hv
  have hnc : ¬ IsChain (· ≤ ·) {w | w ∈ prune Y ∧ v ≤ w} := fun hch ↦
    hcone (hT.countable_of_isChain _ (fun w hw ↦ hYT hw.1.1) hch)
  simp only [IsChain, Set.Pairwise, not_forall] at hnc
  obtain ⟨s, hs, t, ht, -, hcomp⟩ := hnc
  have hinc : Order.IsTreeIncompatible s t := ⟨fun h ↦ hcomp (Or.inl h), fun h ↦ hcomp (Or.inr h)⟩
  rcases firstDiffLt_or_of_incomparable hinc with h | h
  · exact exists_splitPt (isLowerSet_prune hYl) hs.1 ht.1 (hYT hs.1.1) (hYT ht.1.1) hs.2 ht.2 h
  · exact exists_splitPt (isLowerSet_prune hYl) ht.1 hs.1 (hYT ht.1.1) (hYT hs.1.1) ht.2 hs.2 h

end Pruned

/-- The class of the right child of a splitting point `p` lies above `p`. -/
theorem lt_of_mem_cls_right {p x w : A} (hpx : p < x)
    (hw : w ∈ cls ι (lineSeq ι x (Order.succ (ι p)))) : p < w := by
  have hsim : Sim ι (Order.succ (ι p)) w x := lineSeq_eq_iff_sim.mp hw
  by_contra hwp
  have := (sim_iff_of_le ((not_lt.mp hwp).trans hpx.le)).mp hsim p (not_lt.mp hwp) hpx
  exact absurd this (not_le.mpr (Order.lt_succ (ι p)))

/-- The class of the right child of a splitting point `p` is an initial segment of `(p, ∞)`
within the class of `a_p ↾ ‖p‖`. -/
theorem lt_of_mem_cls_right_of_not_mem {p x r w : A} (hpx : p < x) (hpxs : Sim ι (ι p) p x)
    (hpr : p < r) (hr : r ∉ cls ι (lineSeq ι x (Order.succ (ι p))))
    (hw : w ∈ cls ι (lineSeq ι x (Order.succ (ι p)))) : w < r := by
  by_contra hrw
  rw [not_lt] at hrw
  have hwx : Sim ι (Order.succ (ι p)) w x := lineSeq_eq_iff_sim.mp hw
  refine hr (mem_cls_of_sim hw (Sim.symm ((sim_iff_of_le hrw).mpr fun z hz1 hz2 ↦ ?_)))
  have hpz : p < z := hpr.trans_le hz1
  rcases lt_or_ge z x with hzx | hzx
  · have h1 := (sim_iff_of_le hpx.le).mp hpxs z hpz.le hzx
    refine Order.succ_le_of_lt (lt_of_le_of_ne h1 fun h ↦ hpz.ne ?_)
    exact ι.injective h
  · rcases le_total w x with hwx' | hwx'
    · exact absurd (hz2.trans_le hwx') (not_lt.mpr hzx)
    · exact (sim_iff_of_le hwx').mp hwx.symm z hzx hz2

/-- `p` is the largest point of its left child. -/
theorem le_of_mem_cls_left {p w : A} (hw : w ∈ cls ι (lineSeq ι p (Order.succ (ι p)))) :
    w ≤ p :=
  le_of_mem_cls_of_lt (t := lineSeq ι p (Order.succ (ι p))) rfl (Order.lt_succ (ι p)) hw

section Between

variable {Y : Set (Node.{u} Bool)}

/-- **Between two splitting points lies a node.** -/
theorem exists_node_between (hT : IsATree (lineTree ι E)) (hYT : Y ⊆ lineTree ι E)
    (hY : NoAC Y) {p r : A} (hp : p ∈ splitPts ι (prune Y)) (hr : r ∈ splitPts ι (prune Y))
    (hpr : p < r) : ∃ u ∈ prune Y, ∀ w ∈ cls ι u, p < w ∧ w < r := by
  obtain ⟨-, x, hpx, hpxs, hc⟩ := hp
  set c := lineSeq ι x (Order.succ (ι p)) with hcdef
  by_cases hrc : r ∉ cls ι c
  · exact ⟨c, hc, fun w hw ↦ ⟨lt_of_mem_cls_right hpx hw,
      lt_of_mem_cls_right_of_not_mem hpx hpxs hpr hrc hw⟩⟩
  rw [not_not] at hrc
  set wr := lineSeq ι r (Order.succ (ι r)) with hwr
  have hrw : r ∈ cls ι wr := rfl
  obtain ⟨b, hb, hrb, hbw⟩ : ∃ b ∈ prune Y, r ∈ cls ι b ∧ ∀ w ∈ cls ι b, p < w ∧ w ≤ r := by
    rcases le_or_le_of_mem_cls hrc hrw with h | h
    · exact ⟨wr, hr.1, hrw, fun w hw ↦
        ⟨lt_of_mem_cls_right hpx (cls_subset_of_le h hw), le_of_mem_cls_left hw⟩⟩
    · exact ⟨c, hc, hrc, fun w hw ↦
        ⟨lt_of_mem_cls_right hpx hw, le_of_mem_cls_left (cls_subset_of_le h hw)⟩⟩
  have hK : {v | v ∈ lineTree ι E ∧ r ∈ cls ι v}.Countable :=
    hT.countable_of_isChain _ (fun v hv ↦ hv.1) fun s hs t ht _ ↦ le_or_le_of_mem_cls hs.2 ht.2
  obtain ⟨v, ⟨hvY, hbv⟩, hvr⟩ : ∃ v ∈ {w | w ∈ prune Y ∧ b ≤ w}, r ∉ cls ι v := by
    by_contra! hall
    refine not_countable_cone_prune hY hb (Set.Countable.mono ?_ hK)
    intro v hv
    exact ⟨hYT hv.1.1, hall v hv⟩
  refine ⟨v, hvY, fun w hw ↦ ?_⟩
  have h := hbw w (cls_subset_of_le hbv hw)
  exact ⟨h.1, lt_of_le_of_ne h.2 fun he ↦ hvr (he ▸ hw)⟩

end Between

/-- **A Souslin subtree of `T_A` yields a Souslin suborder of `A`** (ZFC). If `X ⊆ T_A` is
uncountable and all its antichains are countable, the splitting points of the pruned downward
closure of `X`, with their own order topology, form a Souslin line. -/
theorem exists_isSuslinLine_of_noAC (hA : Order.IsAronszajnLine A) (hE : IsClub E)
    (hΔ : ∀ x y, x ≠ y → deltaA ι x y < nextE E (min (ι x) (ι y)))
    {X : Set (Node.{u} Bool)} (hX : X ⊆ lineTree ι E) (hXc : ¬ X.Countable) (hno : NoAC X) :
    ∃ S : Set A, @IsSuslinLine S _ (Preorder.topology S) := by
  have hT := isATree_lineTree hA hE hΔ
  set Y := downClosure X with hYdef
  have hYT : Y ⊆ lineTree ι E := fun t ⟨x, hx, htx⟩ ↦ hT.isLowerSet htx (hX hx)
  have hYl : IsLowerSet Y := fun s t hts ⟨x, hx, hsx⟩ ↦ ⟨x, hx, hts.trans hsx⟩
  have hY : NoAC Y := noAC_downClosure hno
  have hY'c : ¬ (prune Y).Countable := fun hc ↦ hXc ((hc.union (countable_diff_prune hY)).mono
    fun x hx ↦ by
      by_cases h : x ∈ prune Y
      · exact Or.inl h
      · exact Or.inr ⟨⟨x, hx, le_rfl⟩, h⟩)
  set S := splitPts ι (prune Y) with hSdef
  have F1 := fun {v} (hv : v ∈ prune Y) ↦ exists_splitPt_of_mem_prune hT hYT hYl hY hv
  have F2 := fun {p r} (hp : p ∈ S) (hr : r ∈ S) (hpr : p < r) ↦
    exists_node_between hT hYT hY hp hr hpr
  -- every splitting point has a splitting point above it, inside its right child
  have Fup : ∀ p ∈ S, ∃ r ∈ S, p < r := by
    intro p hp
    obtain ⟨-, x, hpx, -, hc⟩ := hp
    obtain ⟨r, hr, hrc, -⟩ := F1 hc
    exact ⟨r, hr, lt_of_mem_cls_right hpx hrc⟩
  let _ : TopologicalSpace S := Preorder.topology S
  have : OrderTopology S := ⟨rfl⟩
  -- every nonempty open set of `S` contains `cls u ∩ S ≠ ∅` for a node `u`
  have hopen : ∀ U : Set S, IsOpen U → U.Nonempty → ∃ u ∈ prune Y,
      (∃ q ∈ S, q ∈ cls ι u) ∧ ∀ w (hw : w ∈ S), w ∈ cls ι u → (⟨w, hw⟩ : S) ∈ U := by
    rintro U hU ⟨q, hq⟩
    obtain ⟨r₀, hr₀, hqr₀⟩ := Fup q.1 q.2
    have hmem : U ∈ 𝓝[≥] q := mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hq)
    obtain ⟨r, hqr, hIco⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (u' := ⟨r₀, hr₀⟩) hqr₀).mp hmem
    obtain ⟨u, hu, hcls⟩ := F2 q.2 r.2 hqr
    obtain ⟨p', hp', hp'u, -⟩ := F1 hu
    refine ⟨u, hu, ⟨p', hp', hp'u⟩, fun w hw hwu ↦ hIco ⟨(hcls w hwu).1.le, (hcls w hwu).2⟩⟩
  refine ⟨S, ⟨rfl⟩, ?_, ?_⟩
  · -- the countable chain condition
    refine csSup_le (nonempty_cellularity_set S) ?_
    rintro _ ⟨𝒞, h𝒞, rfl⟩
    refine Cardinal.le_aleph0_iff_set_countable.mpr ?_
    have hex : ∀ U ∈ 𝒞, ∃ u ∈ prune Y, (∃ q ∈ S, q ∈ cls ι u) ∧
        ∀ w (hw : w ∈ S), w ∈ cls ι u → (⟨w, hw⟩ : S) ∈ U := fun U hU ↦
      hopen U (h𝒞.1 U hU).1 (h𝒞.1 U hU).2
    have : Nonempty (Node.{u} Bool) := ⟨⊥⟩
    choose! f hf using hex
    have hmeet : ∀ U ∈ 𝒞, ∀ V ∈ 𝒞, (f V ≤ f U) → U = V := by
      intro U hU V hV hle
      by_contra hne
      obtain ⟨q, hq, hqU⟩ := (hf U hU).2.1
      exact Set.disjoint_left.mp (h𝒞.2 hU hV hne) ((hf U hU).2.2 q hq hqU)
        ((hf V hV).2.2 q hq (cls_subset_of_le hle hqU))
    have hinj : InjOn f 𝒞 := fun U hU V hV h ↦ hmeet U hU V hV (le_of_eq h.symm)
    refine countable_of_injective_of_countable_image hinj (hY _ ?_ ?_)
    · rintro _ ⟨U, hU, rfl⟩
      exact (hf U hU).1.1
    · rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ hne hle
      exact hne (congrArg f (hmeet V hV U hU hle)).symm
  · -- not separable
    intro hsep
    obtain ⟨D, hDc, hDd⟩ := exists_countable_dense S
    obtain ⟨γ, hγ⟩ := Omega1.exists_gt_of_countable (hDc.image fun d : S ↦ ι d.1)
    obtain ⟨v, hv, hγv⟩ : ∃ v ∈ prune Y, γ ≤ v.len := by
      by_contra! hall
      refine hY'c (Set.Countable.mono ?_ (countable_setOf_len_lt hT.countable_level γ))
      intro t ht
      exact ⟨hYT ht.1, hall t ht⟩
    obtain ⟨p₁, hp₁, hp₁v, hvp₁⟩ := F1 hv
    obtain ⟨-, x₁, hpx₁, hpxs₁, hc₁⟩ := id hp₁
    have hc₁v : cls ι (lineSeq ι x₁ (Order.succ (ι p₁))) ⊆ cls ι v := by
      intro w hw
      have hx₁v : x₁ ∈ cls ι v := mem_cls_of_sim hp₁v (hpxs₁.mono hvp₁)
      exact mem_cls_of_sim hx₁v ((lineSeq_eq_iff_sim.mp hw).symm.mono
        (hvp₁.trans (Order.le_succ _)))
    obtain ⟨p₂, hp₂, hp₂c, -⟩ := F1 hc₁
    have hp₁₂ : p₁ < p₂ := lt_of_mem_cls_right hpx₁ hp₂c
    obtain ⟨u, hu, hcls⟩ := F2 hp₁ hp₂ hp₁₂
    obtain ⟨q, hq, hqu, -⟩ := F1 hu
    obtain ⟨d, hdI, hdD⟩ := hDd.inter_open_nonempty (Ioo (⟨p₁, hp₁⟩ : S) ⟨p₂, hp₂⟩) isOpen_Ioo
      ⟨⟨q, hq⟩, (hcls q hqu).1, (hcls q hqu).2⟩
    have hdv : d.1 ∈ cls ι v := mem_cls_of_le_of_le hp₁v (hc₁v hp₂c) hdI.1.le hdI.2.le
    have hdlen : ι d.1 < v.len := (hγ _ (mem_image_of_mem _ hdD)).trans_le hγv
    exact absurd (le_of_mem_cls_of_lt hdv hdlen (hc₁v hp₂c)) (not_le.mpr hdI.2)

end Moore2009.Souslin
