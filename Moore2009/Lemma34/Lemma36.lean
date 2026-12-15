/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Moore2009.Lemma34.Defs
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.CCC
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.ChainClub

/-!
# Moore 2009, Lemma 3.6: fast enough clubs for a Countryman line and a suborder

The MR package proves (`Univ.Minimality.hasCCC`) that `Q = RespCond ιA ιC E` is c.c.c. whenever
the club `E` satisfies the standing hypotheses `CCCHyp` (Moore's proof of Lemma 3.6: `E` inside the
clubs of Lemma 3.3 for chains covering `A²`, and inside the club where the enumerations of `C` and
of its copy in `A` agree on `Δ`). We show that such a club is fast enough: a disjoint sequence of
conditions of `Q` with no pair above `α` whose union respects `E` would be an uncountable
antichain of `Q`.
-/

@[expose] public section

universe u

namespace Moore2009

open Set Order
open Papers.martinez_ranero_wqo_aronszajn_lines_2011
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ
open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

variable {A C : Type u} [LinearOrder A] [LinearOrder C]

/-- A club `E` for which `Q = RespCond ιA ιC E` is c.c.c. is fast enough for `A` and `C`
(Definition 3.5): this direction holds for every sequence of conditions, disjoint or not. -/
theorem isFastEnough_of_hasCCC {ιA : A ≃ Omega1.{u}} {ιC : C ≃ Omega1.{u}} {E : Set Omega1.{u}}
    (hccc : HasCountableChainCondition (RespCond ιA ιC E)) : IsFastEnough ιA ιC E := by
  intro q hq _ hqE α
  by_contra hcon
  push Not at hcon
  let r : Omega1.{u} → RespCond ιA ιC E := fun ξ ↦ ⟨q ξ, hq ξ, hqE ξ⟩
  have hinj : InjOn r (Ioi α) := by
    intro ξ hξ η hη hrr
    by_contra hne
    obtain ⟨ε, hε, hεn⟩ := hcon ξ η hξ hη hne
    have hqq : q ξ = q η := congrArg RespCond.graph hrr
    rw [hqq, Finset.union_self] at hεn
    exact hεn (hqE η ε hε)
  have hanti : IsForcingAntichain (r '' Ioi α) := by
    rw [isForcingAntichain_iff]
    rintro _ ⟨ξ, hξ, rfl⟩ _ ⟨η, hη, rfl⟩ hne
    rw [incompatible_iff, compatible_iff]
    rintro ⟨s, hsξ, hsη⟩
    have hne' : ξ ≠ η := fun h ↦ hne (h ▸ rfl)
    obtain ⟨ε, hε, hεn⟩ := hcon ξ η hξ hη hne'
    exact hεn (Respects.mono (s.respects ε hε) (Finset.union_subset (RespCond.le_iff.mp hsξ)
      (RespCond.le_iff.mp hsη)))
  have hc := hccc.countable_of_isForcingAntichain hanti
  have hIoi : ¬ (Ioi α).Countable := by
    intro h
    obtain ⟨β, hβ⟩ := Omega1.exists_gt_of_countable h
    obtain ⟨γ, hγ⟩ := Omega1.exists_gt (max α β)
    exact lt_irrefl _ ((hβ γ ((le_max_left _ _).trans_lt hγ)).trans
      ((le_max_right _ _).trans_lt hγ))
  exact hIoi (MapsTo.countable_of_injOn (mapsTo_image r _) hinj hc)

/-- **Lemma 3.6** (Moore 2009; ZFC): if `A` is Countryman and `f : C ↪o A`, some club is fast
enough for `A` and `C`. The club is the one of the MR package's c.c.c. argument (`CCCHyp`): inside
the clubs of Lemma 3.3 for countably many chains covering `A²` (M1), inside the club on which `Δ_C`
and `Δ_A ∘ f` agree (M0), and avoiding `0`. -/
theorem exists_club_isFastEnough (hA : IsCountryman A) (ιA : A ≃ Omega1.{u})
    (ιC : C ≃ Omega1.{u}) (f : C ↪o A) : ∃ E : Set Omega1.{u}, IsClub E ∧ IsFastEnough ιA ιC E := by
  have hA' : Order.IsAronszajnLine A := hA.isAronszajnLine
  have hCu : Uncountable C := (Equiv.uncountable_iff ιC).mpr Omega1.uncountable
  have hC' : Order.IsAronszajnLine C := (hA.of_orderEmbedding f hCu).isAronszajnLine
  obtain ⟨K, hKcov, hKch⟩ := hA.exists_isChain
  obtain ⟨E, hE, hEP⟩ := ((clubMany_coherent hC' ιA ιC f).and
    (clubMany_forall_nat fun m ↦ clubMany_chain_iff hA' ιA (hKch m))).exists_club
  have hE0 : IsClub (closurePoints (∅ : Set (Omega1.{u} → Omega1.{u}))) :=
    isClub_closurePoints countable_empty
  have hyp : CCCHyp ιA ιC (E ∩ closurePoints ∅) f K :=
    { aronszajnA := hA'
      aronszajnD := hC'
      club := Omega1.isClub_inter hE hE0
      not_isMin := fun ε hε ↦ hε.2.1
      cover := hKcov
      chain := hKch
      chain_delta := fun ε hε m ↦ (hEP hε.1).2 m
      coherent := fun ε hε ↦ (hEP hε.1).1 }
  exact ⟨_, hyp.club, isFastEnough_of_hasCCC (hasCCC hyp)⟩

end Moore2009
