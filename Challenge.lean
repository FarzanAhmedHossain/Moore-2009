/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Mathlib

/-!
# Challenge: Moore 2009, *A universal Aronszajn line* (beyond Theorem 1.2)

The trusted statement file: WHAT IS CLAIMED. It imports only Mathlib. Each theorem below is stated
with a `sorry` proof (expect "declaration uses 'sorry'" warnings when building this module);
`Solution.lean` proves exactly these statements, and comparator (`lake comparator`, built into
Lake; see the README) checks that the statements agree and that only the axioms `propext`,
`Quot.sound`, `Classical.choice` are used.

The paper is J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), no. 1,
121–131 (doi:10.4310/MRL.2009.v16.n1.a12). Statements are paraphrased and cited by number.
Its Theorem 1.2 (universality of `η_C`) and Proposition 6.1 are not restated here: they are
registered with the related entry `FarzanAhmedHossain/aronszajn-lines-lean`.

* `countryman_iso_of_embedding_of_MA` (`MA(ℵ₁)`; Thm 1.1, isomorphism half, with the embedding
  as a hypothesis): an `ℵ₁`-dense non-stationary Countryman line `A` containing a copy of another
  such line `C` is isomorphic to `C`.
* `countryman_basis_of_MA_clubIso` (`MA(ℵ₁)` + club isomorphism of normal Aronszajn trees;
  Thm 1.1, basis clause, corrected): `C` or `C*` embeds into `D`, for Countryman `C`, `D`.
* `countryman_iso_or_reverse_of_MA_clubIso` (same hypotheses; Thm 1.1, corrected) and
  `countryman_iso_or_reverse_of_PFA` (`PFA`; Thm 1.1 with `PFA` for `MA(ℵ₁)`): any two
  `ℵ₁`-dense non-stationary Countryman lines are isomorphic or reverse isomorphic.
* `normal_aronszajn_trees_clubIso_of_PFA` (`PFA`; not a result of the paper): any two normal
  Aronszajn trees are club isomorphic, i.e. `PFA` implies the extra hypothesis above.
* `countryman_lexSquare_iso_of_MA` (`MA(ℵ₁)`; ingredient of the repair of Lemma 3.11, not the
  lemma itself): `C ×ₗ C ≃o C` for `ℵ₁`-dense non-stationary Countryman `C`.
* `non_countryman_contains_countryman_and_reverse` (`PFA`; Thm 1.3): a non-Countryman Aronszajn
  line contains copies of `C` and of `C*`, for every Countryman line `C`.
* `aronszajn_has_aleph1Dense_nonStationary` (ZFC; Fact 2.3).
* `exists_aleph1Dense_nonStationary_countryman` (ZFC): the hypotheses of Thm 1.1 are
  satisfiable.
* `countryman_no_souslin_suborder` (ZFC; Fact 2.4).
* `no_kurepa_tree_of_PFA` (`PFA`; classical, proved via the §6 remark and Thm 4.2): there are
  no Kurepa trees.

Theorem 1.1 as printed (from `MA(ℵ₁)` alone) is consistently false, so not provable from
`MA(ℵ₁)`: see the README for the erratum and the literature. `PFA` and `MA(ℵ₁)` quantify over
forcing notions in `Type u`, the universe of the linear orders and trees.

The definitions below are inlined character-for-character from `ChallengeDeps.lean`, the
Mathlib-only definition layer that `Solution.lean` imports, so that this module's only import is
Mathlib while the constants it names are the same as on the solution side. Each one copies a
definition of PaperLib, of the Martinez-Ranero package or of the `Moore2009` library (see the
`Mirrors:` comments and README.md).
-/

@[expose] public section

universe u v

namespace UniversalAronszajn

/-! ## 1. Forcing preliminaries

Forcing convention: `q ≤ p` means that `q` is a stronger condition than `p`. -/

section Forcing

variable {P : Type*} [Preorder P]

-- Mirrors: `Forcing.Compat` (PaperLib/SetTheory/Forcing/Basic.lean).
/-- Two conditions are compatible if they have a common strengthening. -/
def Compat (p q : P) : Prop :=
  ∃ r : P, r ≤ p ∧ r ≤ q

-- Mirrors: `Forcing.IsDense` (PaperLib/SetTheory/Forcing/Basic.lean).
/-- `D` is dense: every condition has a strengthening in `D`. -/
def IsDense (D : Set P) : Prop :=
  ∀ p : P, ∃ q ≤ p, q ∈ D

-- Mirrors: `Forcing.IsPredenseBelow` (PaperLib/SetTheory/IteratedProperForcing/ProperPoset.lean).
/-- `S` is predense below `q`: every `r ≤ q` is compatible with some element of `S`. -/
def IsPredenseBelow (q : P) (S : Set P) : Prop := ∀ r ≤ q, ∃ s ∈ S, Compat r s

-- Mirrors: `Forcing.IsMasterFor` (PaperLib/SetTheory/IteratedProperForcing/ProperPoset.lean).
/-- `q` is `(M, D)`-generic: `D ∩ M` is predense below `q`. -/
def IsMasterFor (M D : Set P) (q : P) : Prop := IsPredenseBelow q (D ∩ M)

-- Mirrors: `Forcing.IsMasterCondition` (PaperLib/SetTheory/IteratedProperForcing/ProperPoset.lean).
/-- `q` is an `(M, 𝒟)`-master condition: `q` is `(M, D)`-generic for every `D ∈ 𝒟`. -/
def IsMasterCondition (M : Set P) (𝒟 : Set (Set P)) (q : P) : Prop :=
  ∀ D ∈ 𝒟, IsMasterFor M D q

-- Mirrors: `Order.PFilter.IsGeneric` (PaperLib/SetTheory/Forcing/Basic.lean).
/-- The order filter `G` (Mathlib's `Order.PFilter`) is `𝒟`-generic: it meets every `D ∈ 𝒟`. -/
def IsGenericFilter (𝒟 : Set (Set P)) (G : Order.PFilter P) : Prop :=
  ∀ D ∈ 𝒟, (D ∩ (G : Set P)).Nonempty

end Forcing

/-! ## 2. Martin's Axiom `MA(ℵ₁)` -/

section MA

-- Mirrors: `Order.Compatible` (PaperLib/SetTheory/BanachBiorthogonalConsistency/MartinsAxiom.lean).
/-- Compatibility of two conditions (common lower bound), for a type with `≤`. -/
def Compatible {P : Type*} [LE P] (p q : P) : Prop :=
  ∃ r : P, r ≤ p ∧ r ≤ q

-- Mirrors: `Order.Incompatible`
-- (PaperLib/SetTheory/BanachBiorthogonalConsistency/MartinsAxiom.lean).
/-- Two conditions are incompatible if they have no common lower bound. -/
def Incompatible {P : Type*} [LE P] (p q : P) : Prop :=
  ¬ Compatible p q

-- Mirrors: `Order.IsForcingAntichain`
-- (PaperLib/SetTheory/BanachBiorthogonalConsistency/MartinsAxiom.lean).
/-- A (strong, forcing) antichain: any two distinct elements are incompatible. -/
def IsForcingAntichain {P : Type*} [LE P] (A : Set P) : Prop :=
  A.Pairwise Incompatible

-- Mirrors: `Order.IsDenseSet` (PaperLib/SetTheory/BanachBiorthogonalConsistency/MartinsAxiom.lean).
/-- `D` is (downward) dense: every condition has an extension in `D`. -/
def IsDenseSet {P : Type*} [LE P] (D : Set P) : Prop :=
  ∀ p : P, ∃ q ∈ D, q ≤ p

-- Mirrors: `Order.HasCountableChainCondition`
-- (PaperLib/SetTheory/BanachBiorthogonalConsistency/MartinsAxiom.lean).
/-- The countable chain condition (ccc): every forcing antichain is countable. -/
class HasCountableChainCondition (P : Type*) [LE P] : Prop where
  /-- Every forcing antichain in `P` is countable. -/
  countable_of_isForcingAntichain : ∀ ⦃A : Set P⦄, IsForcingAntichain A → A.Countable

-- Mirrors: `Cardinal.MartinsAxiom`
-- (PaperLib/SetTheory/BanachBiorthogonalConsistency/MartinsAxiom.lean).
/-- **Martin's Axiom at `κ`** (`MA(κ)`): for every nonempty ccc preorder `P : Type u` and every
family `𝒟` of at most `κ` dense subsets of `P`, there is a `𝒟`-generic filter on `P`. -/
def MartinsAxiom (κ : Cardinal.{u}) : Prop :=
  ∀ (P : Type u) [Preorder P] [Nonempty P], HasCountableChainCondition P →
    ∀ (𝒟 : Set (Set P)), (∀ D ∈ 𝒟, IsDenseSet D) →
      Cardinal.mk 𝒟 ≤ κ → ∃ G : Order.PFilter P, IsGenericFilter 𝒟 G

end MA

/-! ## 3. Countable subsets and clubs in `[X]^{≤ω}` -/

-- Mirrors: `Set.CountableSubset` (PaperLib/SetTheory/IteratedProperForcing/CountableClub.lean).
/-- The partially ordered set `[X]^{≤ω}` of countable subsets of a type `X`, ordered by
inclusion. -/
structure CountableSubset (X : Type u) : Type u where
  /-- The underlying subset of `X`. -/
  carrier : Set X
  /-- Countability of `carrier`. -/
  countable' : carrier.Countable

namespace CountableSubset

-- Mirrors: `Set.CountableSubset.instSetLike`.
/-- Each `a : CountableSubset X` is identified with its underlying subset. -/
instance instSetLike (X : Type u) : SetLike (CountableSubset X) X where
  coe := carrier
  coe_injective a b h := by cases a; cases b; congr

-- Mirrors: `Set.CountableSubset.instPartialOrder`.
/-- The inclusion order on `CountableSubset X`. -/
instance instPartialOrder (X : Type u) : PartialOrder (CountableSubset X) :=
  .ofSetLike (CountableSubset X)

variable {X : Type u}

-- Mirrors: `Set.CountableSubset.omegaSup`.
/-- The union `⋃ n, f n` of a sequence of countable subsets. -/
def omegaSup (f : ℕ → CountableSubset X) : CountableSubset X :=
  ⟨⋃ n, (f n : Set X), Set.countable_iUnion fun n ↦ (f n).countable'⟩

-- Mirrors: `Set.CountableSubset.IsOmegaChainClosed`.
/-- `𝒞` is closed under unions of increasing `ω`-sequences. -/
def IsOmegaChainClosed (𝒞 : Set (CountableSubset X)) : Prop :=
  ∀ f : ℕ → CountableSubset X, Monotone f → (∀ n, f n ∈ 𝒞) → omegaSup f ∈ 𝒞

-- Mirrors: `Set.CountableSubset.IsClub`.
/-- `𝒞` is a club in `[X]^{≤ω}`: closed under unions of increasing `ω`-sequences and cofinal. -/
def IsClub (𝒞 : Set (CountableSubset X)) : Prop := IsOmegaChainClosed 𝒞 ∧ IsCofinal 𝒞

end CountableSubset

/-! ## 4. Proper posets and the Proper Forcing Axiom -/

-- Mirrors: `Forcing.IsProper` (PaperLib/SetTheory/IteratedProperForcing/ProperPoset.lean).
/-- A preorder `P : Type u` is **proper** if for every family `D : I → Set P` (`I : Type u`) of
dense lower subsets there is a club `𝒞` in `[I ⊕ P]^{≤ω}` such that for every `Z ∈ 𝒞` every
`p ∈ Z ∩ P` has a `(Z ∩ P, {D i | i ∈ Z ∩ I})`-master strengthening `q ≤ p`. -/
class IsProper (P : Type u) [Preorder P] : Prop where
  /-- Club existence of `(Z ∩ P, {D i | i ∈ Z ∩ I})`-master strengthenings. -/
  exists_club_master :
    ∀ (I : Type u) (D : I → Set P), (∀ i, IsDense (D i)) → (∀ i, IsLowerSet (D i)) →
      ∃ 𝒞 : Set (CountableSubset (I ⊕ P)), CountableSubset.IsClub 𝒞 ∧
        ∀ Z ∈ 𝒞, ∀ p : P, Sum.inr p ∈ Z → ∃ q ≤ p,
          IsMasterCondition (Sum.inr ⁻¹' (Z : Set (I ⊕ P)))
            {D i | i ∈ Sum.inl ⁻¹' (Z : Set (I ⊕ P))} q

-- Mirrors: `Forcing.ProperForcingAxiomAt`
-- (PaperLib/SetTheory/IteratedProperForcing/ProperForcingAxiom.lean).
/-- `PFA(κ)`: for every nonempty proper preorder `P : Type u` and every family `𝒟` of at most `κ`
dense subsets of `P`, there is a `𝒟`-generic filter on `P`. -/
def ProperForcingAxiomAt (κ : Cardinal.{u}) : Prop :=
  ∀ (P : Type u) [Preorder P] [Nonempty P] [IsProper P] (𝒟 : Set (Set P)),
    (∀ D ∈ 𝒟, IsDense D) → Cardinal.mk 𝒟 ≤ κ → ∃ G : Order.PFilter P, IsGenericFilter 𝒟 G

-- Mirrors: `Forcing.ProperForcingAxiom`
-- (PaperLib/SetTheory/IteratedProperForcing/ProperForcingAxiom.lean).
/-- The **Proper Forcing Axiom** `PFA = PFA(ℵ₁)` (for preorders in `Type u`). -/
def ProperForcingAxiom : Prop :=
  ProperForcingAxiomAt (Cardinal.aleph 1 : Cardinal.{u})

/-! ## 5. Aronszajn and Countryman lines -/

-- Mirrors: `Order.IsAronszajnLine` (PaperLib/Topology/Order/SuslinLine/Defs.lean).
/-- An **Aronszajn line**: an uncountable linear order into which neither `ω₁`, nor `ω₁*`, nor any
uncountable set of reals order-embeds. -/
def IsAronszajnLine (X : Type u) [LinearOrder X] : Prop :=
  Uncountable X ∧
    IsEmpty ((Cardinal.aleph.{0} 1).ord.ToType ↪o X) ∧
    IsEmpty (((Cardinal.aleph.{0} 1).ord.ToType)ᵒᵈ ↪o X) ∧
    ∀ S : Set ℝ, Uncountable S → IsEmpty (S ↪o X)

-- Mirrors: `Papers.martinez_ranero_wqo_aronszajn_lines_2011.IsCountryman` (Countryman.lean).
/-- A **Countryman line**: an uncountable linear order whose square, with the coordinatewise
order, is covered by countably many chains. -/
def IsCountryman (C : Type u) [LinearOrder C] : Prop :=
  Uncountable C ∧ ∃ K : ℕ → Set (C × C), (∀ p, ∃ n, p ∈ K n) ∧ ∀ n, IsChain (· ≤ ·) (K n)

/-! ## 6. ℵ₁-dense and non-stationary lines -/

-- Mirrors: `Papers.martinez_ranero_wqo_aronszajn_lines_2011.Omega1` (SumTools.lean).
/-- `ω₁`, as the type of the ordinals below `ω₁` (in `Type u`). -/
abbrev Omega1 : Type u := (Cardinal.aleph.{u} 1).ord.ToType

-- Mirrors: `Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.IsAleph1Dense`
-- (Univ/DefsLine.lean).
/-- `L` is **`ℵ₁`-dense**: `L`, every nonempty open interval `(a, b)` and every ray `(-∞, b)`,
`(a, +∞)` of `L` is uncountable. -/
def IsAleph1Dense (L : Type*) [LinearOrder L] : Prop :=
  Uncountable L ∧ (∀ a b : L, a < b → ¬ (Set.Ioo a b).Countable) ∧
  (∀ b : L, ¬ (Set.Iio b).Countable) ∧ (∀ a : L, ¬ (Set.Ioi a).Countable)

-- Mirrors: `Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.IsNonStationary`
-- (Univ/DefsLine.lean).
/-- `L` is **non-stationary**: there is a continuous increasing filtration `(D ξ)_{ξ < ω₁}` of `L`
by countable sets such that for every `ξ` and every `x ∉ D ξ` the convex component of `x` in
`L ∖ D ξ` has neither a least nor a greatest element. -/
def IsNonStationary (L : Type u) [LinearOrder L] : Prop :=
  ∃ D : Omega1.{u} → Set L, (∀ ξ, (D ξ).Countable) ∧ Monotone D ∧
    (∀ l, Order.IsSuccLimit l → D l = ⋃ ξ < l, D ξ) ∧ (⋃ ξ, D ξ) = Set.univ ∧
    ∀ ξ x, x ∉ D ξ → (¬ ∃ m, IsLeast (Set.ordConnectedComponent (D ξ)ᶜ x) m) ∧
                     (¬ ∃ m, IsGreatest (Set.ordConnectedComponent (D ξ)ᶜ x) m)

/-! ## 7. Set-theoretic trees, `ω₁`-trees, Aronszajn and Kurepa trees -/

section Trees

variable {T : Type u} [PartialOrder T]

-- Mirrors: `Order.IsSetTheoreticTree`
-- (PaperLib/SetTheory/IteratedProperForcing/MartinsAxiomConsequences.lean).
/-- `T` is a **set-theoretic tree**: the strict predecessors of every node are well ordered. -/
def IsSetTheoreticTree (T : Type u) [PartialOrder T] : Prop :=
  ∀ t : T, IsWellOrder (Set.Iio t) (fun x y ↦ x.1 < y.1)

-- Mirrors: `Order.treeHeight`
-- (PaperLib/SetTheory/IteratedProperForcing/MartinsAxiomConsequences.lean).
/-- The **height** of a node: the order type of its strict predecessors. -/
noncomputable def treeHeight (hT : IsSetTheoreticTree T) (t : T) : Ordinal.{u} :=
  @Ordinal.type (Set.Iio t) (fun x y ↦ x.1 < y.1) (hT t)

-- Mirrors: `Order.treeLevel` (PaperLib/SetTheory/Cardinal/EndExtensionTree.lean).
/-- The `α`-th **level** of a set-theoretic tree. -/
def treeLevel (hT : IsSetTheoreticTree T) (α : Ordinal.{u}) : Set T := {t : T | treeHeight hT t = α}

-- Mirrors: `Order.IsTreeChain`
-- (PaperLib/SetTheory/IteratedProperForcing/MartinsAxiomConsequences.lean).
/-- A **chain** of a tree: a set of pairwise comparable nodes. -/
def IsTreeChain (C : Set T) : Prop :=
  IsChain (· ≤ ·) C

-- Mirrors: `Order.IsKappaTree` (PaperLib/SetTheory/Cardinal/EndExtensionTree.lean).
/-- A **`κ`-tree**: a set-theoretic tree whose levels below `κ` are nonempty and of size `< κ`,
and whose level `κ` is empty. -/
def IsKappaTree (κ : Cardinal.{u}) (T : Type u) [PartialOrder T] : Prop :=
  ∃ hT : IsSetTheoreticTree T,
    (∀ α < κ.ord, (treeLevel hT α).Nonempty) ∧
    (∀ α < κ.ord, Cardinal.mk (treeLevel hT α) < κ) ∧
    treeLevel hT κ.ord = ∅

-- Mirrors: `Order.IsKappaTree.isSetTheoreticTree`
-- (PaperLib/SetTheory/Cardinal/EndExtensionTree.lean).
/-- A `κ`-tree is a set-theoretic tree. -/
theorem IsKappaTree.isSetTheoreticTree {κ : Cardinal.{u}} (h : IsKappaTree κ T) :
    IsSetTheoreticTree T := h.1

-- Mirrors: `Order.IsOmega1Tree` (PaperLib/SetTheory/Cardinal/EndExtensionTree.lean).
/-- An **`ω₁`-tree**. -/
def IsOmega1Tree (T : Type u) [PartialOrder T] : Prop := IsKappaTree (Cardinal.aleph 1) T

-- Mirrors: `Moore2009.Kurepa.OmegaOneTree.ofΩ` (Moore2009/Kurepa/Normalize.lean).
/-- The countable ordinal named by a point of `Omega1`. -/
noncomputable def ofΩ (x : Omega1.{u}) : Ordinal.{u} :=
  (Ordinal.ToType.mk.symm x : Set.Iio (Cardinal.aleph.{u} 1).ord).1

-- Mirrors: `Moore2009.restrictHeights` (Moore2009/ClubIso/Abstract.lean).
/-- The restriction `T ↾ C` of a tree to the levels in `C ⊆ ω₁`. -/
def restrictHeights (hT : IsSetTheoreticTree T) (C : Set Omega1.{u}) : Set T :=
  {t | ∃ c ∈ C, treeHeight hT t = ofΩ c}

-- Mirrors: `Moore2009.IsAronszajnTree` (Moore2009/ClubIso/Abstract.lean).
/-- An **Aronszajn tree**: an `ω₁`-tree without uncountable chains. -/
def IsAronszajnTree (T : Type u) [PartialOrder T] : Prop :=
  IsOmega1Tree T ∧ ∀ c : Set T, IsTreeChain c → c.Countable

-- Mirrors: `Moore2009.IsNormalTree` (Moore2009/ClubIso/Abstract.lean).
/-- A **normal** `ω₁`-tree: a root, extensions of every node on every higher level below `ω₁`,
at least two immediate successors of every node, and uniqueness of limit-level nodes with the
same predecessors. -/
structure IsNormalTree (T : Type u) [PartialOrder T] : Prop where
  isOmega1Tree : IsOmega1Tree T
  exists_root : ∃ r : T, ∀ t, r ≤ t
  exists_ext : ∀ (t : T) (α : Ordinal.{u}), treeHeight isOmega1Tree.isSetTheoreticTree t < α →
    α < Ordinal.omega 1 → ∃ t', t < t' ∧ treeHeight isOmega1Tree.isSetTheoreticTree t' = α
  two_le_succ : ∀ t : T, ∃ t₁ t₂, t₁ ≠ t₂ ∧ t ⋖ t₁ ∧ t ⋖ t₂
  hausdorff : ∀ s t : T, Order.IsSuccLimit (treeHeight isOmega1Tree.isSetTheoreticTree s) →
    treeHeight isOmega1Tree.isSetTheoreticTree s = treeHeight isOmega1Tree.isSetTheoreticTree t →
    (∀ v, v < s ↔ v < t) → s = t

-- Mirrors: `Moore2009.ClubIsomorphic` (Moore2009/ClubIso/Abstract.lean).
/-- **Club isomorphism**: `T ↾ C` and `T' ↾ C` are order isomorphic for some club `C ⊆ ω₁`
(Mathlib's `IsClub`). -/
def ClubIsomorphic (T T' : Type u) [PartialOrder T] [PartialOrder T'] : Prop :=
  ∃ (hT : IsSetTheoreticTree T) (hT' : IsSetTheoreticTree T') (C : Set Omega1.{u}),
    IsClub C ∧ Nonempty (restrictHeights hT C ≃o restrictHeights hT' C)

-- Mirrors: `Moore2009.IsCofinalBranchOmega1` (Moore2009/NoKurepa.lean).
/-- A **cofinal branch**: a chain meeting every level below `ω₁`. -/
def IsCofinalBranchOmega1 (hT : IsSetTheoreticTree T) (b : Set T) : Prop :=
  IsTreeChain b ∧ ∀ α < (Cardinal.aleph 1).ord, (b ∩ treeLevel hT α).Nonempty

-- Mirrors: `Moore2009.IsKurepaTree` (Moore2009/NoKurepa.lean).
/-- A **Kurepa tree**: an `ω₁`-tree with countable levels and at least `ℵ₂` cofinal branches. -/
def IsKurepaTree (T : Type u) [PartialOrder T] : Prop :=
  ∃ h : IsOmega1Tree T,
    (∀ α < (Cardinal.aleph 1).ord, Cardinal.mk (treeLevel h.isSetTheoreticTree α) ≤
      Cardinal.aleph0) ∧
    Cardinal.aleph 2 ≤ Cardinal.mk {b : Set T // IsCofinalBranchOmega1 h.isSetTheoreticTree b}

end Trees

-- Mirrors: `Moore2009.StdClubIsoHyp` (Moore2009/ClubIso/Abstract.lean).
/-- **Any two normal Aronszajn trees are club isomorphic** (for trees in `Type u`). -/
def StdClubIsoHyp : Prop :=
  ∀ (T T' : Type u) [PartialOrder T] [PartialOrder T'], IsAronszajnTree T → IsNormalTree T →
    IsAronszajnTree T' → IsNormalTree T' → ClubIsomorphic T T'

/-! ## 8. Souslin suborders -/

-- Mirrors: `TopologicalSpace.IsCellularFamily`
-- (PaperLib/Topology/Metrizable/CardinalInvariants.lean).
/-- A **cellular family**: pairwise disjoint nonempty open sets. -/
def IsCellularFamily {X : Type*} [TopologicalSpace X] (C : Set (Set X)) : Prop :=
  (∀ U ∈ C, IsOpen U ∧ U.Nonempty) ∧ C.Pairwise Disjoint

-- Mirrors: `TopologicalSpace.cellularity` (PaperLib/Topology/Metrizable/CardinalInvariants.lean).
/-- The **cellularity** `c(X)`: the supremum of the sizes of cellular families. -/
noncomputable def cellularity (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sSup {Cardinal.mk C | (C : Set (Set X)) (_ : IsCellularFamily C)}

-- Mirrors: `TopologicalSpace.HasSuslinProperty` (PaperLib/Topology/Cardinal/Defs.lean).
/-- The **Suslin property** (countable chain condition): `c(X) ≤ ℵ₀`. -/
def HasSuslinProperty (X : Type u) [TopologicalSpace X] : Prop :=
  cellularity X ≤ Cardinal.aleph0

-- Mirrors: `TopologicalSpace.IsSuslinLine` (PaperLib/Topology/Order/SuslinLine/Defs.lean).
/-- A **Souslin line**: a linear order with its order topology, ccc and not separable. -/
def IsSuslinLine (X : Type u) [LinearOrder X] [TopologicalSpace X] : Prop :=
  OrderTopology X ∧ HasSuslinProperty X ∧ ¬ TopologicalSpace.SeparableSpace X

-- Mirrors: `Moore2009.HasSouslinSuborder` (Moore2009/NoSouslin.lean).
/-- `L` **contains a Souslin suborder**: some `S ⊆ L`, with the order topology of its induced
order, is a Souslin line. -/
def HasSouslinSuborder (L : Type u) [LinearOrder L] : Prop :=
  ∃ S : Set L, @IsSuslinLine S _ (Preorder.topology S)

end UniversalAronszajn

/-! ## The statements -/

open UniversalAronszajn

/-- **Moore 2009, Theorem 1.1, isomorphism half** (`MA(ℵ₁)`; a weakening of the printed
statement, with the embedding as a hypothesis): if `A` and `C` are `ℵ₁`-dense non-stationary
Countryman lines and `C` order-embeds into `A`, then `A` and `C` are order-isomorphic. -/
theorem countryman_iso_of_embedding_of_MA (hMA : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {A C : Type u} [LinearOrder A] [LinearOrder C]
    (hA : IsCountryman A) (hAd : IsAleph1Dense A) (hAns : IsNonStationary A)
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C)
    (hCA : Nonempty (C ↪o A)) : Nonempty (A ≃o C) := by
  sorry

/-- **Moore 2009, Theorem 1.1, basis clause, corrected** (`MA(ℵ₁)` and club isomorphism of
normal Aronszajn trees): for Countryman lines `C` and `D`, `C` or its reverse `C*` order-embeds
into `D`. (As printed, from `MA(ℵ₁)` alone, it is consistently false; see the README.) -/
theorem countryman_basis_of_MA_clubIso (hMA : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (hCI : StdClubIsoHyp.{u}) {C D : Type u} [LinearOrder C] [LinearOrder D]
    (hC : IsCountryman C) (hD : IsCountryman D) :
    Nonempty (C ↪o D) ∨ Nonempty (Cᵒᵈ ↪o D) := by
  sorry

/-- **Moore 2009, Theorem 1.1, corrected** (`MA(ℵ₁)` and club isomorphism of normal Aronszajn
trees): any two `ℵ₁`-dense non-stationary Countryman lines are isomorphic or reverse
isomorphic. -/
theorem countryman_iso_or_reverse_of_MA_clubIso
    (hMA : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) (hCI : StdClubIsoHyp.{u})
    {A C : Type u} [LinearOrder A] [LinearOrder C]
    (hA : IsCountryman A) (hAd : IsAleph1Dense A) (hAns : IsNonStationary A)
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C) :
    Nonempty (A ≃o C) ∨ Nonempty (A ≃o Cᵒᵈ) := by
  sorry

/-- **Moore 2009, Theorem 1.1 under `PFA`** (the printed hypothesis `MA(ℵ₁)` replaced by the
stronger `PFA`): any two `ℵ₁`-dense non-stationary Countryman lines are isomorphic or reverse
isomorphic. -/
theorem countryman_iso_or_reverse_of_PFA (hPFA : ProperForcingAxiom.{u})
    {A C : Type u} [LinearOrder A] [LinearOrder C]
    (hA : IsCountryman A) (hAd : IsAleph1Dense A) (hAns : IsNonStationary A)
    (hC : IsCountryman C) (hCd : IsAleph1Dense C) (hCns : IsNonStationary C) :
    Nonempty (A ≃o C) ∨ Nonempty (A ≃o Cᵒᵈ) := by
  sorry

/-- **Club isomorphism of normal Aronszajn trees under `PFA`** (not a result of Moore 2009; the
hypothesis of the corrected Theorem 1.1, classically known to follow from `PFA`): any two normal
Aronszajn trees are club isomorphic. -/
theorem normal_aronszajn_trees_clubIso_of_PFA (hPFA : ProperForcingAxiom.{u})
    (T T' : Type u) [PartialOrder T] [PartialOrder T'] (hT : IsAronszajnTree T)
    (hTn : IsNormalTree T) (hT' : IsAronszajnTree T') (hT'n : IsNormalTree T') :
    ClubIsomorphic T T' := by
  sorry

/-- **Ingredient of the repair of Moore 2009, Lemma 3.11** (`MA(ℵ₁)`): an `ℵ₁`-dense
non-stationary Countryman line `C` is order-isomorphic to its lexicographic square `C ×ₗ C`.
This is not Lemma 3.11 itself: that lemma is about every Countryman line and asserts the
existence of a suborder `C₀ ⊆ C`; its general case is not formalized (see the README). -/
theorem countryman_lexSquare_iso_of_MA (hMA : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {C : Type u} [LinearOrder C] (hC : IsCountryman C) (hCd : IsAleph1Dense C)
    (hCns : IsNonStationary C) : Nonempty (C ×ₗ C ≃o C) := by
  sorry

/-- **Moore 2009, Theorem 1.3** (`PFA`): an Aronszajn line that is not Countryman contains copies
of both `C` and `C*`, for every Countryman line `C`. -/
theorem non_countryman_contains_countryman_and_reverse (hPFA : ProperForcingAxiom.{u})
    {A : Type u} [LinearOrder A] (hA : IsAronszajnLine A) (hnot : ¬ IsCountryman A)
    {C : Type u} [LinearOrder C] (hC : IsCountryman C) :
    Nonempty (C ↪o A) ∧ Nonempty (Cᵒᵈ ↪o A) := by
  sorry

/-- **Moore 2009, Fact 2.3** (ZFC): every Aronszajn line has an uncountable suborder that is
`ℵ₁`-dense and non-stationary. -/
theorem aronszajn_has_aleph1Dense_nonStationary {A : Type u} [LinearOrder A]
    (hA : IsAronszajnLine A) :
    ∃ S : Set A, ¬ S.Countable ∧ IsAleph1Dense S ∧ IsNonStationary S := by
  sorry

/-- **Satisfiability of the hypotheses of Theorem 1.1** (ZFC): there is an `ℵ₁`-dense
non-stationary Countryman line. -/
theorem exists_aleph1Dense_nonStationary_countryman :
    ∃ (C : Type u) (_ : LinearOrder C), IsCountryman C ∧ IsAleph1Dense C ∧ IsNonStationary C := by
  sorry

/-- **Moore 2009, Fact 2.4** (ZFC): a Countryman line contains no Souslin suborder. -/
theorem countryman_no_souslin_suborder {C : Type u} [LinearOrder C] (hC : IsCountryman C) :
    ¬ HasSouslinSuborder C := by
  sorry

/-- **No Kurepa trees under `PFA`** (classical, due to Baumgartner). Proved from the remark in
Moore 2009, §6, that the conclusion of Theorem 4.2 rules out Kurepa trees (a ZFC implication),
and Theorem 4.2 under `PFA`; the remark itself is not stated here. -/
theorem no_kurepa_tree_of_PFA (hPFA : ProperForcingAxiom.{u}) (T : Type u) [PartialOrder T] :
    ¬ IsKurepaTree T := by
  sorry
