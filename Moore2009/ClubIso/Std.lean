/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.ClubIso.Abstract
public import Moore2009.ClubIso.Main

/-!
# The standard club isomorphism hypothesis implies `ClubIsoHyp`

`Moore2009.ClubIsoHyp` quantifies over the trees `S ↾ E₀` of sequences with `IsNormalOn S E₀`.
This file shows that each such tree, as an abstract partial order, is a normal Aronszajn tree in
the textbook sense (in fact infinitely splitting), and that a club isomorphism in the textbook
sense between two of them gives the order isomorphism `S ↾ E ≃o T ↾ E` asked for by `ClubIsoHyp`.

Re-indexing: let `e` enumerate `E₀` increasingly (`Moore2009.enumSet`). The height of a node `s`
of `S ↾ E₀` is the ordinal of `e⁻¹ (len s)` (`Moore2009.treeHeight_restrictClub`), so level `α`
of `S ↾ E₀` is level `e α` of `S`; for a club `C`, `e[C]` is a club
(`Moore2009.isClub_image_enumSet`) and `(S ↾ E₀) ↾ C = S ↾ e[C]`
(`Moore2009.restrictClubImageIso`).

## Main declarations

* `Moore2009.isNormalTreeInf_restrictClub`: `S ↾ E₀` is an Aronszajn tree, normal and infinitely
  splitting.
* `Moore2009.clubIsoHyp_of_stdInf`, `Moore2009.clubIsoHyp_of_std`, `Moore2009.clubIsoHyp_of_stdKMM`:
  each form of "any two normal Aronszajn trees are club isomorphic" implies `ClubIsoHyp`.
* `Moore2009.exists_aronszajn_normalInf`: infinitely splitting normal Aronszajn trees exist (in
  ZFC), so the abstract hypotheses are not vacuous.

PFA implies the abstract hypotheses: `Moore2009.stdClubIsoHyp_of_pfa` and its variants, in
`Moore2009/ClubIso/StdPFA.lean` (the form used in the proof of Theorem 1.1 also follows from PFA
directly, by `Moore2009.clubIsoHyp_of_pfa`).
-/

@[expose] public section

universe u

namespace Moore2009

open Set Order Ordinal
open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
open Moore2009.Kurepa.OmegaOneTree (ofΩ ofΩ_lt)

/-! ### Enumerating a club -/

/-- An uncountable subset of `ω₁` has order type `ω₁`. -/
theorem type_eq_of_not_countable {E : Set Omega1.{u}} (hE : ¬ E.Countable) :
    Ordinal.type (α := E) (· < ·) = Ordinal.type (α := Omega1.{u}) (· < ·) := by
  refine le_antisymm (Ordinal.type_le_iff'.mpr ⟨⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩⟩)
    (not_lt.mp fun hlt ↦ hE ?_)
  rw [Ordinal.type_toType] at hlt
  have h := Cardinal.lt_ord.mp hlt
  rw [Ordinal.card_type, ← Cardinal.succ_aleph0, Order.lt_succ_iff,
    Cardinal.mk_le_aleph0_iff] at h
  exact Set.countable_coe_iff.mp h

/-- The increasing enumeration of a club of `ω₁`. -/
noncomputable def enumSet {E : Set Omega1.{u}} (hE : IsClub E) : Omega1.{u} ≃o E :=
  OrderIso.ofRelIsoLT (Classical.choice (Ordinal.type_eq.mp
    (type_eq_of_not_countable (Minimality.IsClub.not_countable hE)).symm))

theorem enumSet_symm_eq {E : Set Omega1.{u}} {hE : IsClub E} {γ : Omega1.{u}} (hγ : γ ∈ E)
    {x : Omega1.{u}} (h : γ = enumSet hE x) : (enumSet hE).symm ⟨γ, hγ⟩ = x := by
  rw [OrderIso.symm_apply_eq]
  exact Subtype.ext h

theorem image_enumSet_subset {E : Set Omega1.{u}} (hE : IsClub E) (C : Set Omega1.{u}) :
    (fun c ↦ (enumSet hE c : Omega1.{u})) '' C ⊆ E := by
  rintro _ ⟨c, -, rfl⟩
  exact (enumSet hE c).2

/-- The image of a club under the enumeration of a club is a club. -/
theorem isClub_image_enumSet {E₀ : Set Omega1.{u}} (hE₀ : IsClub E₀) {C : Set Omega1.{u}}
    (hC : IsClub C) : IsClub ((fun c ↦ (enumSet hE₀ c : Omega1.{u})) '' C) := by
  set e := enumSet hE₀
  refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun d hd hdne a ha ↦ ?_, fun γ ↦ ?_⟩
  · have haE : a ∈ E₀ := dirSupClosed_iff_of_linearOrder.mp hE₀.dirSupClosed
      (hd.trans (image_enumSet_subset hE₀ C)) hdne ha
    have hd'C : {c | (e c : Omega1) ∈ d} ⊆ C := fun c hc ↦ by
      obtain ⟨c', hc', hcc'⟩ := hd hc
      rwa [show c = c' from e.injective (Subtype.ext hcc'.symm)]
    have hd'ne : {c | (e c : Omega1) ∈ d}.Nonempty := by
      obtain ⟨y, hy⟩ := hdne
      obtain ⟨c, -, rfl⟩ := hd hy
      exact ⟨c, hy⟩
    have hlub : IsLUB {c | (e c : Omega1) ∈ d} (e.symm ⟨a, haE⟩) := by
      refine ⟨fun c hc ↦ ?_, fun b hb ↦ ?_⟩
      · rw [← e.le_iff_le, e.apply_symm_apply]
        exact ha.1 hc
      · rw [← e.le_iff_le, e.apply_symm_apply]
        change a ≤ (e b : Omega1)
        refine ha.2 fun y hy ↦ ?_
        obtain ⟨c, -, rfl⟩ := hd hy
        exact e.le_iff_le.mpr (hb hy)
    exact ⟨_, dirSupClosed_iff_of_linearOrder.mp hC.dirSupClosed hd'C hd'ne hlub, by simp⟩
  · obtain ⟨y, hy, hγy⟩ := hE₀.isCofinal γ
    obtain ⟨c, hc, hle⟩ := hC.isCofinal (e.symm ⟨y, hy⟩)
    refine ⟨_, ⟨c, hc, rfl⟩, hγy.trans ?_⟩
    have := e.monotone hle
    rw [e.apply_symm_apply] at this
    exact this

/-! ### `S ↾ E₀` as an abstract tree -/

section Restrict

variable {β : Type} {S : Set (Node.{u} β)} {E₀ : Set Omega1.{u}}

theorem isSetTheoreticTree_restrictClub (S : Set (Node.{u} β)) (E : Set Omega1.{u}) :
    IsSetTheoreticTree (restrictClub S E) :=
  (isSetTheoreticTree_endExtensionTree Omega1.{u} β).subtype {s | s ∈ S ∧ s.len ∈ E}

/-- **Heights in `S ↾ E₀`**: the height of `s` is the ordinal of `e⁻¹ (len s)`. -/
theorem treeHeight_restrictClub (hN : IsNormalOn S E₀) (s : restrictClub S E₀) :
    treeHeight (isSetTheoreticTree_restrictClub S E₀) s =
      ofΩ ((enumSet hN.isClub).symm ⟨s.1.len, s.2.2⟩) := by
  set e := enumSet hN.isClub
  refine treeHeight_eq_ofΩ _ s _
    (fun v ↦ ⟨e.symm ⟨v.1.1.len, v.1.2.2⟩,
      e.symm.lt_iff_lt.mpr (Node.len_lt_of_lt (show v.1.1 < s.1 from v.2))⟩)
    (fun a b hab ↦ e.symm.lt_iff_lt.mpr (Node.len_lt_of_lt (show a.1.1 < b.1.1 from hab))) ?_
  rintro ⟨y, hy⟩
  have hγ : (e y : Omega1) < s.1.len := by
    have := e.lt_iff_lt.mpr hy
    rw [e.apply_symm_apply] at this
    exact this
  have hl : (s.1.trunc (e y)).len = e y := Node.len_trunc_of_le hγ.le
  refine ⟨⟨⟨s.1.trunc (e y), hN.isATree.trunc_mem s.2.1 _, by rw [hl]; exact (e y).2⟩,
    Node.trunc_lt hγ⟩, Subtype.ext ?_⟩
  exact enumSet_symm_eq _ hl

theorem mem_restrictHeights_restrictClub (hN : IsNormalOn S E₀) {C : Set Omega1.{u}}
    (s : restrictClub S E₀) :
    s ∈ restrictHeights (isSetTheoreticTree_restrictClub S E₀) C ↔
      (enumSet hN.isClub).symm ⟨s.1.len, s.2.2⟩ ∈ C := by
  simp only [restrictHeights, mem_ofPred_eq, treeHeight_restrictClub hN]
  constructor
  · rintro ⟨c, hc, h⟩
    rwa [ofΩ_injective h]
  · intro h
    exact ⟨_, h, rfl⟩

theorem isOmega1Tree_restrictClub (hN : IsNormalOn S E₀) : IsOmega1Tree (restrictClub S E₀) := by
  set e := enumSet hN.isClub
  have hA := isSetTheoreticTree_restrictClub S E₀
  have hlev : ∀ x : Omega1.{u}, treeLevel hA (ofΩ x) = {s | s.1.len = (e x : Omega1)} := by
    intro x
    ext s
    rw [mem_treeLevel_iff, treeHeight_restrictClub hN]
    change _ ↔ s.1.len = (e x : Omega1)
    constructor
    · intro h
      rw [← ofΩ_injective h, e.apply_symm_apply]
    · intro h
      rw [enumSet_symm_eq _ h]
  refine isOmega1Tree_iff.mpr ⟨hA, fun α hα ↦ ?_, fun α hα ↦ ?_, ?_⟩
  · rw [← ofΩ_toΩ α hα, hlev]
    obtain ⟨t, ht⟩ := hN.isATree.nonempty_level (e (toΩ α hα))
    exact ⟨⟨t, (mem_level.mp ht).1, (mem_level.mp ht).2 ▸ (e _).2⟩, (mem_level.mp ht).2⟩
  · rw [← ofΩ_toΩ α hα, hlev]
    exact ((hN.isATree.countable_level (e (toΩ α hα))).preimage Subtype.val_injective).mono
      fun s hs ↦ mem_level.mpr ⟨s.2.1, hs⟩
  · ext s
    simp only [mem_treeLevel_iff, treeHeight_restrictClub hN, mem_empty_iff_false, iff_false]
    exact (ofΩ_lt_omega1 _).ne

theorem isAronszajnTree_restrictClub (hN : IsNormalOn S E₀) :
    IsAronszajnTree (restrictClub S E₀) := by
  refine ⟨isOmega1Tree_restrictClub hN, fun c hc ↦ ?_⟩
  have h1 := hN.isATree.countable_of_isChain (Subtype.val '' c)
    (by rintro _ ⟨s, -, rfl⟩; exact s.2.1)
    (IsChain.image_of_map_rel _ _ Subtype.val (fun _ _ h ↦ h) hc)
  exact (mapsTo_image Subtype.val c).countable_of_injOn Subtype.val_injective.injOn h1

/-- Immediate successors in `S ↾ E₀` are the extensions of length the next point of `E₀`. -/
theorem covBy_restrictClub_iff (hN : IsNormalOn S E₀) {s t : restrictClub S E₀} :
    s ⋖ t ↔ s.1 ≤ t.1 ∧ t.1.len = nextE E₀ s.1.len := by
  have hcof := hN.isClub.isCofinal
  constructor
  · intro h
    have hlt : s.1 < t.1 := h.lt
    have hle : nextE E₀ s.1.len ≤ t.1.len := nextE_le t.2.2 (Node.len_lt_of_lt hlt)
    refine ⟨hlt.le, le_antisymm (not_lt.mp fun hgt ↦ ?_) hle⟩
    let w : restrictClub S E₀ := ⟨t.1.trunc (nextE E₀ s.1.len), hN.isATree.trunc_mem t.2.1 _,
      by rw [Node.len_trunc_of_le hle]; exact nextE_mem hcof _⟩
    have hsw : s < w := by
      change s.1 < t.1.trunc _
      refine lt_of_le_of_ne (ClubIso.Node.le_trunc_of_le hlt.le (lt_nextE hcof _).le)
        fun heq ↦ ?_
      have := congrArg (fun x : Node.{u} β ↦ x.len) heq
      rw [Node.len_trunc_of_le hle] at this
      exact (lt_nextE hcof _).ne this
    have hwt : w < t := show t.1.trunc _ < t.1 from Node.trunc_lt hgt
    exact h.2 hsw hwt
  · rintro ⟨hle, hlen⟩
    have hlt' : s.1.len < t.1.len := by
      rw [hlen]
      exact lt_nextE hcof _
    refine ⟨lt_of_le_of_ne (show s ≤ t from hle)
      fun h ↦ hlt'.ne (congrArg (fun x : restrictClub S E₀ ↦ x.1.len) h), fun v hsv hvt ↦ ?_⟩
    have h1 := nextE_le v.2.2 (Node.len_lt_of_lt (show s.1 < v.1 from hsv))
    have h2 : v.1.len < t.1.len := Node.len_lt_of_lt (show v.1 < t.1 from hvt)
    rw [hlen] at h2
    exact h1.not_gt h2

theorem infinite_covBy_restrictClub (hN : IsNormalOn S E₀) (s : restrictClub S E₀) :
    {t' | s ⋖ t'}.Infinite := by
  intro hfin
  apply hN.infinite_succ s.1 s.2.1 s.2.2
  refine (hfin.image Subtype.val).subset fun t ht ↦ ?_
  obtain ⟨htS, hst, htlen⟩ := ht
  have htE : t.len ∈ E₀ := by
    rw [htlen]
    exact nextE_mem hN.isClub.isCofinal _
  exact ⟨⟨t, htS, htE⟩, (covBy_restrictClub_iff hN).mpr ⟨hst, htlen⟩, rfl⟩

theorem exists_ext_restrictClub (hN : IsNormalOn S E₀) (s : restrictClub S E₀)
    (α : Ordinal.{u}) (hsα : treeHeight (isSetTheoreticTree_restrictClub S E₀) s < α)
    (hα : α < ω₁) : ∃ t', s < t' ∧ treeHeight (isSetTheoreticTree_restrictClub S E₀) t' = α := by
  set e := enumSet hN.isClub
  rw [treeHeight_restrictClub hN, ← ofΩ_toΩ α hα, ofΩ_lt_ofΩ] at hsα
  have hγ : s.1.len < (e (toΩ α hα) : Omega1) := by
    have := e.lt_iff_lt.mpr hsα
    rw [e.apply_symm_apply] at this
    exact this
  obtain ⟨t, htS, hst, htlen⟩ := hN.isPruned s.1 s.2.1 _ hγ.le
  refine ⟨⟨t, htS, htlen ▸ (e _).2⟩,
    lt_of_le_of_ne hst fun h ↦
      hγ.ne ((congrArg (fun x : restrictClub S E₀ ↦ x.1.len) h).trans htlen), ?_⟩
  rw [treeHeight_restrictClub hN, enumSet_symm_eq _ htlen, ofΩ_toΩ]

theorem hausdorff_restrictClub (hN : IsNormalOn S E₀) (s t : restrictClub S E₀)
    (hl : IsSuccLimit (treeHeight (isSetTheoreticTree_restrictClub S E₀) s))
    (hst : treeHeight (isSetTheoreticTree_restrictClub S E₀) s =
      treeHeight (isSetTheoreticTree_restrictClub S E₀) t)
    (hpred : ∀ v, v < s ↔ v < t) : s = t := by
  have hA := isSetTheoreticTree_restrictClub S E₀
  have hlen : s.1.len = t.1.len := by
    rw [treeHeight_restrictClub hN, treeHeight_restrictClub hN] at hst
    exact congrArg Subtype.val ((enumSet hN.isClub).symm.injective (ofΩ_injective hst))
  apply Subtype.ext
  refine hN.hausdorff hlen ?_ fun γ hγ hγs ↦ ?_
  · obtain ⟨v₀, hv₀s, -⟩ := hA.exists_lt_treeHeight_eq hl.bot_lt
    refine ⟨fun hmin ↦ ?_, fun η hη ↦ ?_⟩
    · have h0 := Node.len_lt_of_lt (show v₀.1 < s.1 from hv₀s)
      exact h0.not_ge (hmin h0.le)
    have hne : (E₀ ∩ Iic η).Nonempty := ⟨⊥, hN.bot_mem, mem_Iic.mpr bot_le⟩
    have hbdd : BddAbove (E₀ ∩ Iic η) := ⟨η, fun _ h ↦ h.2⟩
    have hξ₀E : sSup (E₀ ∩ Iic η) ∈ E₀ :=
      dirSupClosed_iff_of_linearOrder.mp hN.isClub.dirSupClosed inter_subset_left hne
        (isLUB_csSup hne hbdd)
    have hξ₀η : sSup (E₀ ∩ Iic η) ≤ η := csSup_le hne fun _ h ↦ h.2
    have hξ₀s : sSup (E₀ ∩ Iic η) < s.1.len := hξ₀η.trans_lt hη
    let v : restrictClub S E₀ := ⟨s.1.trunc (sSup (E₀ ∩ Iic η)), hN.isATree.trunc_mem s.2.1 _,
      by rw [Node.len_trunc_of_le hξ₀s.le]; exact hξ₀E⟩
    have hvs : v < s := show s.1.trunc _ < s.1 from Node.trunc_lt hξ₀s
    obtain ⟨w, hvw, hws⟩ := exists_between_of_isSuccLimit hA hl hvs
    refine ⟨w.1.len, w.2.2, ?_, Node.len_lt_of_lt (show w.1 < s.1 from hws)⟩
    by_contra hle
    have h1 : w.1.len ≤ sSup (E₀ ∩ Iic η) := le_csSup hbdd ⟨w.2.2, not_lt.mp hle⟩
    have h2 : v.1.len < w.1.len := Node.len_lt_of_lt (show v.1 < w.1 from hvw)
    have h3 : v.1.len = sSup (E₀ ∩ Iic η) := Node.len_trunc_of_le hξ₀s.le
    rw [h3] at h2
    exact h1.not_gt h2
  · let v : restrictClub S E₀ := ⟨s.1.trunc γ, hN.isATree.trunc_mem s.2.1 _,
      by rw [Node.len_trunc_of_le hγs.le]; exact hγ⟩
    have hvt : v < t := (hpred v).mp (show s.1.trunc γ < s.1 from Node.trunc_lt hγs)
    have := Node.eq_trunc_of_le (show v.1 ≤ t.1 from hvt.le)
    rw [Node.len_trunc_of_le hγs.le] at this
    exact this.symm

/-- **`S ↾ E₀` is a normal Aronszajn tree**, infinitely splitting. -/
theorem isNormalTreeInf_restrictClub (hN : IsNormalOn S E₀) :
    IsAronszajnTree (restrictClub S E₀) ∧ IsNormalTreeInf (restrictClub S E₀) := by
  refine ⟨isAronszajnTree_restrictClub hN, ⟨⟨isOmega1Tree_restrictClub hN, ?_,
    exists_ext_restrictClub hN, fun s ↦ ?_, hausdorff_restrictClub hN⟩,
    infinite_covBy_restrictClub hN⟩⟩
  · exact ⟨⟨⊥, hN.bot_mem_tree, by simpa using hN.bot_mem⟩,
      fun t ↦ show (⊥ : Node.{u} β) ≤ t.1 from bot_le⟩
  · obtain ⟨t₁, h₁, t₂, h₂, hne⟩ := (infinite_covBy_restrictClub hN s).nontrivial
    exact ⟨t₁, t₂, hne, h₁, h₂⟩

/-- **Re-indexing**: `(S ↾ E₀) ↾ C` is `S ↾ e[C]`, for `e` the enumeration of `E₀`. -/
def restrictClubImageIso (hN : IsNormalOn S E₀) (C : Set Omega1.{u}) :
    restrictClub S ((fun c ↦ (enumSet hN.isClub c : Omega1.{u})) '' C) ≃o
      restrictHeights (isSetTheoreticTree_restrictClub S E₀) C where
  toFun s := ⟨⟨s.1, s.2.1, image_enumSet_subset hN.isClub C s.2.2⟩,
    (mem_restrictHeights_restrictClub hN _).mpr (by
      obtain ⟨c, hc, hce⟩ := s.2.2
      rwa [enumSet_symm_eq _ hce.symm])⟩
  invFun t := ⟨t.1.1, t.1.2.1, ⟨_, (mem_restrictHeights_restrictClub hN _).mp t.2, by simp⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end Restrict

/-! ### The bridge -/

/-- **The standard hypothesis implies `ClubIsoHyp`** (infinitely splitting form, the weakest). -/
theorem clubIsoHyp_of_stdInf (h : StdClubIsoHypInf.{u}) : ClubIsoHyp.{u} := by
  intro S T E₀ hS hT
  obtain ⟨hA1, hA2⟩ := isNormalTreeInf_restrictClub hS
  obtain ⟨hB1, hB2⟩ := isNormalTreeInf_restrictClub hT
  obtain ⟨_hA, _hB, C, hC, ⟨φ⟩⟩ := h _ _ hA1 hA2 hB1 hB2
  exact ⟨_, isClub_image_enumSet hS.isClub hC,
    ⟨(restrictClubImageIso hS C).trans (φ.trans (restrictClubImageIso hT C).symm)⟩⟩

/-- **"Any two normal Aronszajn trees are club isomorphic" implies `ClubIsoHyp`.** -/
theorem clubIsoHyp_of_std (h : StdClubIsoHyp.{u}) : ClubIsoHyp.{u} :=
  clubIsoHyp_of_stdInf (stdClubIsoHypInf_of_std h)

/-- The same for normality in the sense of Krueger–Martinez Mendoza. -/
theorem clubIsoHyp_of_stdKMM (h : StdClubIsoHypKMM.{u}) : ClubIsoHyp.{u} :=
  clubIsoHyp_of_std (stdClubIsoHyp_of_kmm h)

/-- Infinitely splitting normal Aronszajn trees exist (`S ↾ E₀` for Todorčević's coherent tree):
the abstract hypotheses quantify over a nonempty class. -/
theorem exists_aronszajn_normalInf :
    ∃ (T : Type u) (_ : PartialOrder T), IsAronszajnTree T ∧ IsNormalTreeInf T := by
  obtain ⟨E₀, hN⟩ := exists_isNormalOn_cohTree.{u}
  exact ⟨restrictClub cohTree E₀, inferInstance, isNormalTreeInf_restrictClub hN⟩

end Moore2009
