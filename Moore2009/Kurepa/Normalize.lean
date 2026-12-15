/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.Kurepa.Product
public import PaperLib.SetTheory.Cardinal.EndExtensionTree

/-!
# Representing an `ω₁`-tree by a tree of sequences

Moore 2009, §6 (supporting the remark on Kurepa trees). For an `ω₁`-tree `T` (PaperLib's
`Order.IsOmega1Tree`), code the nodes of each (countable) level injectively by natural numbers,
`c : T → ℕ`, and send `t` to the sequence `φ t ∈ ℕ^{<ω₁}` of length `ht t + 1` listing the codes of
its predecessors (and of `t` itself), level by level. Then `φ` is an order embedding
(`le_iff_phi_le_phi`), the downward closure `K` of its range is a tree of sequences with nonempty
countable levels, and `b ↦ ↓φ[b]` maps the cofinal branches of `T` injectively to the cofinal
branches of `K` (`exists_nodeTree`). This also handles non-Hausdorff trees: `K` is Hausdorff
automatically, distinct limit nodes of `T` with the same predecessors having the same image of
their predecessors but distinct values at their own level.
-/

@[expose] public section

universe u

namespace Moore2009.Kurepa

open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
open Cardinal Set Order

namespace OmegaOneTree

variable {T : Type u} [PartialOrder T] (h : IsOmega1Tree T)

/-- The height of a node as an element of `ω₁`. -/
noncomputable def H (t : T) : Omega1.{u} :=
  Ordinal.ToType.mk ⟨treeHeight h.isSetTheoreticTree t, h.isKappaTree.treeHeight_lt t⟩

/-- The ordinal of an element of `ω₁`. -/
noncomputable def ofΩ (x : Omega1.{u}) : Ordinal.{u} :=
  (Ordinal.ToType.mk.symm x : Set.Iio (Cardinal.aleph.{u} 1).ord).1

theorem ofΩ_lt (x : Omega1.{u}) : ofΩ x < (Cardinal.aleph.{u} 1).ord :=
  (Ordinal.ToType.mk.symm x).2

variable {h}

theorem H_eq_iff {t : T} {x : Omega1.{u}} :
    H h t = x ↔ treeHeight h.isSetTheoreticTree t = ofΩ x := by
  constructor
  · rintro rfl
    simp [H, ofΩ]
  · intro hx
    apply Ordinal.ToType.mk.symm.injective
    rw [H, OrderIso.symm_apply_apply]
    exact Subtype.ext hx

theorem H_lt_H {s t : T} (hst : s < t) : H h s < H h t := by
  unfold H
  rw [OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
  exact h.isSetTheoreticTree.treeHeight_lt_of_lt hst

theorem H_mono {s t : T} (hst : s ≤ t) : H h s ≤ H h t := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (H_lt_H hlt).le

/-- Two predecessors of `t` of the same height are equal. -/
theorem eq_of_le_of_H_eq {s s' t : T} (hs : s ≤ t) (hs' : s' ≤ t) (hH : H h s = H h s') :
    s = s' := by
  rcases h.isSetTheoreticTree.comparable_of_le_common hs hs' with hle | hle
  · rcases hle.eq_or_lt with heq | hlt
    · exact heq
    · exact absurd hH (H_lt_H hlt).ne
  · rcases hle.eq_or_lt with heq | hlt
    · exact heq.symm
    · exact absurd hH (H_lt_H hlt).ne'

theorem exists_le_H_eq {t : T} {x : Omega1.{u}} (hx : x ≤ H h t) : ∃ s ≤ t, H h s = x := by
  rcases hx.eq_or_lt with rfl | hlt
  · exact ⟨t, le_rfl, rfl⟩
  have hlt' : ofΩ x < treeHeight h.isSetTheoreticTree t := by
    have := (Ordinal.ToType.mk.symm.lt_iff_lt).mpr hlt
    unfold H at this
    rw [OrderIso.symm_apply_apply] at this
    exact this
  obtain ⟨s, hst, hs⟩ := h.isSetTheoreticTree.exists_lt_treeHeight_eq hlt'
  exact ⟨s, hst.le, H_eq_iff.mpr hs⟩

variable (h)

open Classical in
/-- The predecessor of `t` at height `x` (junk `t` if there is none). -/
noncomputable def pred (x : Omega1.{u}) (t : T) : T :=
  if hx : ∃ s ≤ t, H h s = x then hx.choose else t

variable {h}

theorem pred_spec {t : T} {x : Omega1.{u}} (hx : x ≤ H h t) :
    pred h x t ≤ t ∧ H h (pred h x t) = x := by
  have hx' := exists_le_H_eq hx
  simp only [pred, hx', ↓reduceDIte]
  exact hx'.choose_spec

theorem pred_eq_of_le {s t : T} (hst : s ≤ t) {x : Omega1.{u}} (hx : x ≤ H h s) :
    pred h x t = pred h x s := by
  have h1 := pred_spec (h := h) (hx.trans (H_mono hst))
  have h2 := pred_spec (h := h) hx
  exact eq_of_le_of_H_eq h1.1 (h2.1.trans hst) (h1.2.trans h2.2.symm)

theorem pred_H (t : T) : pred h (H h t) t = t :=
  eq_of_le_of_H_eq (pred_spec (h := h) le_rfl).1 le_rfl (pred_spec (h := h) le_rfl).2

theorem countable_H_eq (x : Omega1.{u}) : {t : T | H h t = x}.Countable := by
  have hlt : #(treeLevel h.isSetTheoreticTree (ofΩ x)) < Order.succ ℵ₀ := by
    rw [Cardinal.succ_aleph0]
    exact h.isKappaTree.mk_treeLevel_lt (ofΩ_lt x)
  have hc := Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp (Order.lt_succ_iff.mp hlt))
  refine hc.mono fun t ht ↦ ?_
  exact H_eq_iff.mp ht

variable (h)

/-- Injective codes of the levels. -/
noncomputable def levelCode (x : Omega1.{u}) : {r : T | H h r = x} → ℕ :=
  (countable_H_eq (h := h) x).to_subtype.exists_injective_nat.choose

theorem levelCode_injective (x : Omega1.{u}) : Function.Injective (levelCode h x) :=
  (countable_H_eq (h := h) x).to_subtype.exists_injective_nat.choose_spec

/-- A code of `t` that is injective on each level. -/
noncomputable def code (t : T) : ℕ := levelCode h (H h t) ⟨t, rfl⟩

variable {h}

theorem code_injOn {s t : T} (hH : H h s = H h t) (hc : code h s = code h t) : s = t := by
  have key : ∀ x y (hs : H h s = x) (ht : H h t = y), x = y →
      levelCode h x ⟨s, hs⟩ = levelCode h y ⟨t, ht⟩ → s = t := by
    rintro x y hs ht rfl hxy
    exact congrArg Subtype.val (levelCode_injective h x hxy)
  exact key _ _ rfl rfl hH hc

variable (h)

/-- `φ t`: the codes of the predecessors of `t` and of `t` itself, a sequence of length
`ht t + 1`. -/
noncomputable def phi (t : T) : Node.{u} ℕ :=
  ⟨Order.succ (H h t), fun i ↦ code h (pred h i.1 t)⟩

variable {h}

@[simp] theorem len_phi (t : T) : (phi h t).len = Order.succ (H h t) := rfl

theorem phi_mono {s t : T} (hst : s ≤ t) : phi h s ≤ phi h t := by
  refine ⟨Order.succ_le_succ (H_mono hst), fun i hi ↦ ?_⟩
  change code h (pred h i s) = code h (pred h i t)
  rw [pred_eq_of_le hst (Order.lt_succ_iff.mp hi)]

theorem phi_injective : Function.Injective (phi h) := by
  intro s t hst
  obtain ⟨hl, hv⟩ := Order.EndExtensionTree.ext_iff.mp hst
  have hH : H h s = H h t := Order.succ_injective hl
  have := hv (H h s) (Order.lt_succ (H h s))
  change code h (pred h (H h s) s) = code h (pred h (H h s) t) at this
  rw [pred_H, hH, pred_H] at this
  exact code_injOn hH this

theorem le_of_phi_le_phi {s t : T} (hst : phi h s ≤ phi h t) : s ≤ t := by
  have hH : H h s ≤ H h t := Order.succ_le_succ_iff.mp hst.1
  obtain ⟨hr, hrH⟩ := pred_spec (h := h) hH
  have heq : phi h (pred h (H h s) t) = phi h s :=
    Node.eq_of_le_of_len_eq (phi_mono hr) hst (by simp [hrH])
  rw [← phi_injective heq]
  exact hr

theorem le_iff_phi_le_phi {s t : T} : phi h s ≤ phi h t ↔ s ≤ t :=
  ⟨le_of_phi_le_phi, phi_mono⟩

variable (h)

/-- The downward closure of the range of `φ`. -/
def nodeTree : Set (Node.{u} ℕ) := {s | ∃ t, s ≤ phi h t}

variable {h}

theorem isLowerSet_nodeTree : IsLowerSet (nodeTree h) := by
  rintro s s' hs' ⟨t, ht⟩
  exact ⟨t, hs'.trans ht⟩

theorem exists_H_eq (x : Omega1.{u}) : ∃ t : T, H h t = x := by
  obtain ⟨t, ht⟩ := h.isKappaTree.treeLevel_nonempty (ofΩ_lt x)
  exact ⟨t, H_eq_iff.mpr ht⟩

theorem level_nodeTree_nonempty (x : Omega1.{u}) : (level (nodeTree h) x).Nonempty := by
  obtain ⟨t, rfl⟩ := exists_H_eq (h := h) x
  exact ⟨(phi h t).trunc (H h t), ⟨t, Node.trunc_le _ _⟩,
    Node.len_trunc_of_le (Order.le_succ _)⟩

theorem level_nodeTree_countable (x : Omega1.{u}) : (level (nodeTree h) x).Countable := by
  have hc : {r : T | H h r ≤ x}.Countable := by
    refine ((Omega1.countable_Iic x).biUnion fun y _ ↦ countable_H_eq (h := h) y).mono ?_
    intro r hr
    exact mem_biUnion (mem_Iic.mpr hr) rfl
  refine (hc.image fun r ↦ (phi h r).trunc x).mono ?_
  rintro s ⟨⟨t, hst⟩, hsl⟩
  have hs : s = (phi h t).trunc x := by rw [← hsl]; exact (Node.eq_trunc_of_le hst).symm
  by_cases htx : H h t ≤ x
  · exact ⟨t, htx, hs.symm⟩
  · push Not at htx
    obtain ⟨hr, hrH⟩ := pred_spec (h := h) htx.le
    refine ⟨pred h x t, hrH.le, ?_⟩
    rw [hs]
    refine Node.trunc_eq_trunc_of_le (phi_mono hr) ?_
    rw [len_phi, hrH]
    exact Order.le_succ x

/-- The cofinal branches of `T` (PaperLib's `Order.IsCofinalBranch _ ℵ₁`). -/
abbrev Branches (h : IsOmega1Tree T) : Type u :=
  {b : Set T // IsTreeChain b ∧
    ∀ α < (Cardinal.aleph 1).ord, (b ∩ treeLevel h.isSetTheoreticTree α).Nonempty}

theorem Branches.exists_H_eq (b : Branches h) (x : Omega1.{u}) : ∃ t ∈ b.1, H h t = x := by
  obtain ⟨t, htb, ht⟩ := b.2.2 (ofΩ x) (ofΩ_lt x)
  exact ⟨t, htb, H_eq_iff.mpr ht⟩

/-- The image of a cofinal branch of `T`. -/
def branchImage (b : Set T) : Set (Node.{u} ℕ) := {s | ∃ t ∈ b, s ≤ phi h t}

theorem isCofinalBranch_branchImage (b : Branches h) :
    IsCofinalBranch (nodeTree h) (branchImage (h := h) b.1) := by
  refine ⟨fun s ⟨t, _, hst⟩ ↦ ⟨t, hst⟩, ?_, fun x ↦ ?_⟩
  · rintro s ⟨t, htb, hst⟩ s' ⟨t', ht'b, hst'⟩ -
    by_cases htt : t = t'
    · subst htt
      exact Node.le_total_of_le hst hst'
    rcases b.2.1 htb ht'b htt with hle | hle
    · exact Node.le_total_of_le (hst.trans (phi_mono hle)) hst'
    · exact Node.le_total_of_le hst (hst'.trans (phi_mono hle))
  · obtain ⟨t, htb, rfl⟩ := b.exists_H_eq x
    exact ⟨(phi h t).trunc (H h t), ⟨t, htb, Node.trunc_le _ _⟩,
      Node.len_trunc_of_le (Order.le_succ _)⟩

theorem branchImage_subset {b b' : Branches h}
    (hbb : branchImage (h := h) b.1 ⊆ branchImage (h := h) b'.1) : b.1 ⊆ b'.1 := by
  intro t htb
  obtain ⟨t', ht'b, hle⟩ := hbb ⟨t, htb, le_rfl⟩
  have htt' : t ≤ t' := le_of_phi_le_phi hle
  obtain ⟨t'', ht''b, hH⟩ := b'.exists_H_eq (H h t)
  by_cases h23 : t'' = t'
  · subst h23
    rwa [eq_of_le_of_H_eq htt' le_rfl hH.symm]
  rcases b'.2.1 ht''b ht'b h23 with hle' | hle'
  · rwa [eq_of_le_of_H_eq htt' hle' hH.symm]
  · rwa [eq_of_le_of_H_eq (htt'.trans hle') le_rfl hH.symm]

theorem branchImage_injective :
    Function.Injective fun b : Branches h ↦
      (⟨branchImage (h := h) b.1, isCofinalBranch_branchImage b⟩ :
        {c : Set (Node.{u} ℕ) // IsCofinalBranch (nodeTree h) c}) := by
  intro b b' hbb
  have hbb' : branchImage (h := h) b.1 = branchImage (h := h) b'.1 := congrArg Subtype.val hbb
  exact Subtype.ext (Subset.antisymm (branchImage_subset hbb'.le) (branchImage_subset hbb'.ge))

end OmegaOneTree

open OmegaOneTree in
/-- Every `ω₁`-tree `T` is represented by a downward closed tree of sequences `K ⊆ ℕ^{<ω₁}` with
nonempty countable levels and at least as many cofinal branches as `T`. -/
theorem exists_nodeTree {T : Type u} [PartialOrder T] (h : IsOmega1Tree T) :
    ∃ K : Set (Node.{u} ℕ), IsLowerSet K ∧
      (∀ α, (level K α).Nonempty ∧ (level K α).Countable) ∧
      #(Branches h) ≤ #{c : Set (Node.{u} ℕ) // IsCofinalBranch K c} :=
  ⟨nodeTree h, isLowerSet_nodeTree,
    fun α ↦ ⟨level_nodeTree_nonempty α, level_nodeTree_countable α⟩,
    Cardinal.mk_le_of_injective branchImage_injective⟩

end Moore2009.Kurepa
