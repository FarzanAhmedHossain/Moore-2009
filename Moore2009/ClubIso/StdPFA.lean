/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.ClubIso.Abstract
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.ClubIso.Main

/-!
# PFA implies the abstract club isomorphism hypotheses

`Moore2009.stdClubIsoHyp_of_pfa`: under PFA, any two textbook-normal Aronszajn trees are club
isomorphic (`StdClubIsoHyp`), and likewise for the other normality conventions
(`stdClubIsoHypKMM_of_pfa`, `stdClubIsoHypInf_of_pfa`) and the (2′) forms
(`stdClubIsoHyp2_of_pfa`, `stdClubIsoHyp2KMM_of_pfa`, `stdClubIsoHyp2Inf_of_pfa`).

The proof codes an abstract rooted Hausdorff Aronszajn tree `T` as a lower set of sequences
`Moore2009.StdPFA.codeTree` in `Node ℕ`: a node `t` goes to the sequence of length `ht t` whose
entry `γ` is the (level-wise injective) code of the predecessor of `t` at height `γ + 1`. This is
a length-preserving order embedding, its image is an Aronszajn tree in the sense of
Martinez-Ranero, and it is pruned as soon as every node has uncountably many nodes above it. The
club isomorphism theorem of Martinez-Ranero under PFA (`Univ.ClubIso.exists_clubIso`) then
transports back to `restrictHeights`.
-/

@[expose] public section

universe u

namespace Moore2009.StdPFA

open Set Order
open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
open Moore2009.Kurepa.OmegaOneTree

variable {T : Type u} [PartialOrder T] (h : IsOmega1Tree T)

/-- `ψ t`: entry `γ < ht t` is the code of the predecessor of `t` at height `γ + 1`. -/
noncomputable def psi (t : T) : Node.{u} ℕ :=
  ⟨H h t, fun i ↦ code h (pred h (succ i.1) t)⟩

variable {h}

@[simp] theorem len_psi (t : T) : (psi h t).len = H h t := rfl

theorem psi_mono {s t : T} (hst : s ≤ t) : psi h s ≤ psi h t := by
  refine ⟨H_mono (h := h) hst, fun i hi ↦ ?_⟩
  change code h (pred h (succ i) s) = code h (pred h (succ i) t)
  rw [pred_eq_of_le hst (Order.succ_le_of_lt hi)]

theorem psi_pred {t : T} {x : Omega1.{u}} (hx : x ≤ H h t) :
    psi h (pred h x t) = (psi h t).trunc x := by
  obtain ⟨hp, hpH⟩ := pred_spec (h := h) hx
  refine Node.eq_of_le_of_len_eq (psi_mono hp) (Node.trunc_le _ _) ?_
  rw [Node.len_trunc_of_le hx, len_psi, hpH]

/-- The predecessors of `s` at successor heights are read off `ψ s`. -/
theorem pred_succ_eq_of_psi_eq {s t : T} (hH : H h s = H h t) (he : psi h s = psi h t)
    {γ : Omega1.{u}} (hγ : γ < H h s) : pred h (succ γ) s = pred h (succ γ) t := by
  have hv := (Order.EndExtensionTree.ext_iff.mp he).2 γ hγ
  change code h (pred h (succ γ) s) = code h (pred h (succ γ) t) at hv
  have h1 := (pred_spec (h := h) (Order.succ_le_of_lt hγ)).2
  have h2 := (pred_spec (h := h) (Order.succ_le_of_lt (hH ▸ hγ))).2
  exact code_injOn (h1.trans h2.symm) hv

/-- Same-height injectivity, for a rooted Hausdorff `ω₁`-tree. -/
theorem eq_of_psi_eq (hroot : ∃ r : T, ∀ t, r ≤ t)
    (hhaus : ∀ s t : T, IsSuccLimit (treeHeight h.isSetTheoreticTree s) →
      treeHeight h.isSetTheoreticTree s = treeHeight h.isSetTheoreticTree t →
      (∀ v, v < s ↔ v < t) → s = t)
    {s t : T} (hH : H h s = H h t) (he : psi h s = psi h t) : s = t := by
  have hT := h.isSetTheoreticTree
  have hht : treeHeight hT s = treeHeight hT t := by
    rw [H_eq_iff.mp hH.symm, H_eq_iff.mp rfl]
  rcases Ordinal.zero_or_succ_or_isSuccLimit (treeHeight hT s) with h0 | ⟨o, ho⟩ | hl
  · obtain ⟨r, hr⟩ := hroot
    have key : ∀ x : T, treeHeight hT x = 0 → x = r := fun x hx ↦ by
      rcases (hr x).eq_or_lt with h1 | h1
      · exact h1.symm
      · exact absurd hx (hT.treeHeight_lt_of_lt h1).ne_bot
    exact (key s h0).trans (key t (hht ▸ h0)).symm
  · -- successor height: `s` is its own predecessor at height `succ (H v)`
    have hlt : o < treeHeight hT s := ho ▸ Order.lt_succ o
    obtain ⟨v, hvs, hv⟩ := hT.exists_lt_treeHeight_eq hlt
    have hHv : H h v < H h s := H_lt_H hvs
    have hps : pred h (succ (H h v)) s = s := by
      obtain ⟨hp, hpH⟩ := pred_spec (h := h) (Order.succ_le_of_lt hHv)
      rcases hp.eq_or_lt with hp | hp
      · exact hp
      · exfalso
        have hvp : v < pred h (succ (H h v)) s := by
          rcases hT.comparable_of_le_common hvs.le hp.le with h1 | h1
          · refine lt_of_le_of_ne h1 fun h2 ↦ ?_
            rw [← h2] at hpH
            exact (Order.lt_succ (H h v)).ne hpH
          · exact absurd (H_mono (h := h) h1) (by rw [hpH]; exact not_le.mpr (Order.lt_succ _))
        have h1 := hT.treeHeight_lt_of_lt hvp
        have h2 := hT.treeHeight_lt_of_lt hp
        rw [← ho] at h2
        rw [hv] at h1
        exact (Order.lt_succ_iff.mp h2).not_gt h1
    have hst := pred_succ_eq_of_psi_eq hH he hHv
    rw [hps] at hst
    have hsucc : succ (H h v) = H h t := by
      rw [← hH, ← (pred_spec (h := h) (Order.succ_le_of_lt hHv)).2, hps]
    rw [hst, hsucc, pred_H]
  · refine hhaus s t hl hht fun v ↦ ?_
    have key : ∀ a b : T, H h a = H h b → psi h a = psi h b → ∀ v, v < a → v < b := by
      intro a b hab he v hva
      have hγ : H h v < H h a := H_lt_H hva
      have hp := pred_succ_eq_of_psi_eq hab he hγ
      obtain ⟨hpa, hpH⟩ := pred_spec (h := h) (Order.succ_le_of_lt hγ)
      obtain ⟨hpb, -⟩ := pred_spec (h := h) (Order.succ_le_of_lt (hab ▸ hγ))
      have hvp : v < pred h (succ (H h v)) a := by
        rcases hT.comparable_of_le_common hva.le hpa with h1 | h1
        · refine lt_of_le_of_ne h1 fun h2 ↦ (Order.lt_succ (H h v)).ne ?_
          rw [← hpH, ← h2]
        · exact absurd (H_mono (h := h) h1) (by rw [hpH]; exact not_le.mpr (Order.lt_succ _))
      exact hvp.trans_le (hp ▸ hpb)
    exact ⟨key s t hH he v, key t s hH.symm he.symm v⟩

/-- `ψ` is injective on a rooted Hausdorff `ω₁`-tree. -/
theorem psi_injective (hroot : ∃ r : T, ∀ t, r ≤ t)
    (hhaus : ∀ s t : T, IsSuccLimit (treeHeight h.isSetTheoreticTree s) →
      treeHeight h.isSetTheoreticTree s = treeHeight h.isSetTheoreticTree t →
      (∀ v, v < s ↔ v < t) → s = t) : Function.Injective (psi h) :=
  fun _ _ he ↦ eq_of_psi_eq hroot hhaus (congrArg Order.EndExtensionTree.len he) he

/-- `ψ` reflects the order. -/
theorem le_of_psi_le_psi (hroot : ∃ r : T, ∀ t, r ≤ t)
    (hhaus : ∀ s t : T, IsSuccLimit (treeHeight h.isSetTheoreticTree s) →
      treeHeight h.isSetTheoreticTree s = treeHeight h.isSetTheoreticTree t →
      (∀ v, v < s ↔ v < t) → s = t)
    {s t : T} (hst : psi h s ≤ psi h t) : s ≤ t := by
  have hH : H h s ≤ H h t := Node.len_le_of_le hst
  obtain ⟨hp, hpH⟩ := pred_spec (h := h) hH
  have he : psi h (pred h (H h s) t) = psi h s := by
    rw [psi_pred hH]
    exact Node.eq_trunc_of_le hst
  rw [← eq_of_psi_eq hroot hhaus hpH he]
  exact hp

variable (h) in
/-- The coded tree: the range of `ψ`. -/
noncomputable def codeTree : Set (Node.{u} ℕ) := range (psi h)

theorem isLowerSet_codeTree : IsLowerSet (codeTree h) := by
  rintro _ a hab ⟨t, rfl⟩
  have hx : a.len ≤ H h t := Node.len_le_of_le hab
  refine ⟨pred h a.len t, ?_⟩
  rw [psi_pred hx]
  exact Node.eq_trunc_of_le hab

theorem level_codeTree (x : Omega1.{u}) :
    level (codeTree h) x = psi h '' {t | H h t = x} := by
  ext a
  constructor
  · rintro ⟨⟨t, rfl⟩, hx⟩
    exact ⟨t, hx, rfl⟩
  · rintro ⟨t, hx, rfl⟩
    exact ⟨⟨t, rfl⟩, hx⟩

theorem isATree_codeTree (hA : ∀ c : Set T, IsTreeChain c → c.Countable)
    (hroot : ∃ r : T, ∀ t, r ≤ t)
    (hhaus : ∀ s t : T, IsSuccLimit (treeHeight h.isSetTheoreticTree s) →
      treeHeight h.isSetTheoreticTree s = treeHeight h.isSetTheoreticTree t →
      (∀ v, v < s ↔ v < t) → s = t) : IsATree (codeTree h) where
  isLowerSet := isLowerSet_codeTree
  not_countable hc := by
    refine Omega1.not_countable_univ ((hc.image fun a : Node.{u} ℕ ↦ a.len).mono ?_)
    intro x _
    obtain ⟨t, rfl⟩ := exists_H_eq (h := h) x
    exact ⟨psi h t, ⟨t, rfl⟩, rfl⟩
  countable_level x := by
    rw [level_codeTree]
    exact (countable_H_eq x).image _
  countable_of_isChain c hc hch := by
    have h1 : IsTreeChain (psi h ⁻¹' c) := by
      intro a ha b hb hab
      rcases hch ha hb (fun h' ↦ hab (psi_injective hroot hhaus h')) with h2 | h2
      · exact Or.inl (le_of_psi_le_psi hroot hhaus h2)
      · exact Or.inr (le_of_psi_le_psi hroot hhaus h2)
    refine ((hA _ h1).image (psi h)).mono fun a ha ↦ ?_
    obtain ⟨t, rfl⟩ := hc ha
    exact ⟨t, ha, rfl⟩

theorem isPruned_codeTree (habove : ∀ t : T, ¬ {t' | t ≤ t'}.Countable) :
    IsPruned (codeTree h) := by
  rintro _ ⟨t, rfl⟩ γ hγ
  rw [len_psi] at hγ
  have hc : {r : T | H h r ≤ γ}.Countable := by
    refine ((Omega1.countable_Iic γ).biUnion fun y _ ↦ countable_H_eq (h := h) y).mono ?_
    intro r hr
    exact mem_biUnion (mem_Iic.mpr hr) rfl
  obtain ⟨t', htt', ht'γ⟩ : ∃ t', t ≤ t' ∧ γ < H h t' := by
    by_contra hne
    push Not at hne
    exact habove t (hc.mono fun r hr ↦ hne r hr)
  obtain ⟨hp, hpH⟩ := pred_spec (h := h) ht'γ.le
  have htp : t ≤ pred h γ t' := by
    rcases h.isSetTheoreticTree.comparable_of_le_common htt' hp with h1 | h1
    · exact h1
    · have := H_mono (h := h) h1
      rw [hpH] at this
      exact le_of_eq (eq_of_le_of_H_eq h1 le_rfl (by rw [hpH]; exact le_antisymm this hγ)).symm
  exact ⟨psi h (pred h γ t'), ⟨_, rfl⟩, psi_mono htp, by rw [len_psi, hpH]⟩

/-- Membership in `T ↾ C` is membership of the height in `C`. -/
theorem mem_restrictHeights_iff (hT : IsSetTheoreticTree T) {C : Set Omega1.{u}} (t : T) :
    t ∈ restrictHeights hT C ↔ H h t ∈ C := by
  constructor
  · rintro ⟨c, hc, hct⟩
    rwa [H_eq_iff.mpr hct]
  · intro ht
    exact ⟨_, ht, H_eq_iff.mp rfl⟩

/-- The coding restricted to the levels in `C`, as an order embedding. -/
noncomputable def restrictEmb (hroot : ∃ r : T, ∀ t, r ≤ t)
    (hhaus : ∀ s t : T, IsSuccLimit (treeHeight h.isSetTheoreticTree s) →
      treeHeight h.isSetTheoreticTree s = treeHeight h.isSetTheoreticTree t →
      (∀ v, v < s ↔ v < t) → s = t)
    (hT : IsSetTheoreticTree T) (C : Set Omega1.{u}) :
    restrictHeights hT C ↪o restrictClub (codeTree h) C :=
  OrderEmbedding.ofMapLEIff
    (fun t ↦ ⟨psi h t.1, ⟨t.1, rfl⟩, (mem_restrictHeights_iff (h := h) hT t.1).mp t.2⟩)
    fun _ _ ↦ ⟨fun hab ↦ le_of_psi_le_psi hroot hhaus hab,
      fun hab ↦ psi_mono (h := h) hab⟩

/-- The coding restricted to the levels in `C`: `T ↾ C ≃o codeTree ↾ C`. -/
noncomputable def restrictIso (hroot : ∃ r : T, ∀ t, r ≤ t)
    (hhaus : ∀ s t : T, IsSuccLimit (treeHeight h.isSetTheoreticTree s) →
      treeHeight h.isSetTheoreticTree s = treeHeight h.isSetTheoreticTree t →
      (∀ v, v < s ↔ v < t) → s = t)
    (hT : IsSetTheoreticTree T) (C : Set Omega1.{u}) :
    restrictHeights hT C ≃o restrictClub (codeTree h) C :=
  OrderIso.ofSurjective (restrictEmb hroot hhaus hT C) <| by
    rintro ⟨_, ⟨t, rfl⟩, ht⟩
    exact ⟨⟨t, (mem_restrictHeights_iff (h := h) hT t).mpr ht⟩, rfl⟩

end Moore2009.StdPFA

namespace Moore2009

open Set Order
open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
open StdPFA

/-- Under PFA, any two Krueger–Martinez Mendoza normal Aronszajn trees are club isomorphic. -/
theorem stdClubIsoHypKMM_of_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) : StdClubIsoHypKMM.{u} := by
  intro T T' _ _ hA hN hA' hN'
  have hS := isATree_codeTree (h := hA.1) hA.2 hN.exists_root hN.hausdorff
  have hS' := isATree_codeTree (h := hA'.1) hA'.2 hN'.exists_root hN'.hausdorff
  obtain ⟨E, hE, F, -⟩ := ClubIso.exists_clubIso hPFA hS hS'
    (isPruned_codeTree hN.not_countable_above) (isPruned_codeTree hN'.not_countable_above)
  have hT := hA.1.isSetTheoreticTree
  have hT' := hA'.1.isSetTheoreticTree
  exact ⟨hT, hT', E, hE, ⟨(restrictIso hN.exists_root hN.hausdorff hT E).trans
    (F.trans (restrictIso hN'.exists_root hN'.hausdorff hT' E).symm)⟩⟩

/-- **PFA implies `StdClubIsoHyp`**: under PFA, any two textbook-normal Aronszajn trees are club
isomorphic. -/
theorem stdClubIsoHyp_of_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) : StdClubIsoHyp.{u} :=
  stdClubIsoHyp_of_kmm (stdClubIsoHypKMM_of_pfa hPFA)

/-- Under PFA, any two infinitely splitting normal Aronszajn trees are club isomorphic. -/
theorem stdClubIsoHypInf_of_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) : StdClubIsoHypInf.{u} :=
  stdClubIsoHypInf_of_std (stdClubIsoHyp_of_pfa hPFA)

/-- PFA implies (2′) of Krueger–Martinez Mendoza verbatim (`StdClubIsoHyp2KMM`). -/
theorem stdClubIsoHyp2KMM_of_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) :
    StdClubIsoHyp2KMM.{u} :=
  stdClubIsoHyp2KMM_of_kmm (stdClubIsoHypKMM_of_pfa hPFA)

/-- PFA implies (2′) for textbook-normal trees (`StdClubIsoHyp2`). -/
theorem stdClubIsoHyp2_of_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) : StdClubIsoHyp2.{u} :=
  stdClubIsoHyp2_of_std (stdClubIsoHyp_of_pfa hPFA)

/-- PFA implies (2′) for infinitely splitting normal trees (`StdClubIsoHyp2Inf`). -/
theorem stdClubIsoHyp2Inf_of_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) :
    StdClubIsoHyp2Inf.{u} :=
  stdClubIsoHyp2Inf_of_stdInf (stdClubIsoHypInf_of_pfa hPFA)

end Moore2009
