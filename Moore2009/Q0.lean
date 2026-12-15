/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality.Dense

/-!
# Moore 2009, §3: `Q₀` is not c.c.c.

J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131, §3, remark after
Definition 3.1: the poset `Q₀` of finite order preserving partial maps `A → C` (reverse
inclusion) fails the countable chain condition. Moore gives no argument ("for any number of
reasons"). We give the simplest one, in ZFC, for any nonempty `A` and uncountable `C`: the
one-point maps `{(a, c)}`, for a fixed `a` and `c ∈ C`, form an uncountable antichain, since two
of them have no common extension in `Q₀`.

Conditions of `Q₀` are the MR package's `Univ.Minimality.OrderCond` graphs; two conditions are
compatible iff some condition contains both.
-/

@[expose] public section

universe u

namespace Moore2009

open Papers.martinez_ranero_wqo_aronszajn_lines_2011.Univ.Minimality

/-- §3 (Moore 2009; ZFC): `Q₀` is not c.c.c.: it has an uncountable antichain. -/
theorem not_ccc_Q0 {A C : Type u} [LinearOrder A] [LinearOrder C] [Nonempty A]
    [Uncountable C] :
    ∃ S : Set (Finset (A × C)), ¬ S.Countable ∧ (∀ q ∈ S, OrderCond q) ∧
      ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → ¬ ∃ r, OrderCond r ∧ q ⊆ r ∧ q' ⊆ r := by
  obtain ⟨a⟩ := ‹Nonempty A›
  have hinj : Function.Injective fun c : C ↦ ({(a, c)} : Finset (A × C)) := by
    intro c c' h
    simpa using h
  refine ⟨Set.range fun c : C ↦ ({(a, c)} : Finset (A × C)), ?_, ?_, ?_⟩
  · intro h
    have := h.to_subtype
    have : Countable C := Countable.of_equiv _ (Equiv.ofInjective _ hinj).symm
    exact not_countable this
  · rintro _ ⟨c, rfl⟩ p hp p' hp'
    simp only [Finset.mem_singleton] at hp hp'
    subst hp hp'
    simp
  · rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩ hne ⟨r, hr, h1, h2⟩
    have := hr.eq_of_eq (h1 (Finset.mem_singleton_self _)) (h2 (Finset.mem_singleton_self _)) rfl
    exact hne (by simp only at this; rw [this])

end Moore2009
