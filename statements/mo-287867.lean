import Mathlib

/-!
# Variety of locally residually nilpotent groups

Source: https://mathoverflow.net/questions/287867
Credit: ＠StanislavHronek94
Problem by Giles Gardam (MathOverflow; CC BY-SA 4.0).

The question: *Does there exist a variety of groups in which all finitely generated groups are
residually nilpotent, and which contains some finitely generated group that is not nilpotent?
That is, can a variety be locally residually nilpotent but not locally nilpotent?* This file
states the affirmative answer.

Conventions: a variety of groups is the class of all groups satisfying a set of laws
`W : Set (FreeGroup ℕ)`; a group `G` satisfies the law `w` if every homomorphism
`FreeGroup ℕ →* G` sends `w` to `1`. Groups are taken in `Type`; this loses nothing because
finitely generated groups are countable. Finitely generated is `Group.FG G`. Residually
nilpotent means that the terms of the lower central series intersect trivially,
`⨅ k, Subgroup.lowerCentralSeries ⊤ k = ⊥` (equivalent to: every non-identity element survives in some
nilpotent quotient). Not nilpotent is `¬ Group.IsNilpotent G`.
-/

namespace OMA.S_mo_287867

theorem main : ∃ W : Set (FreeGroup ℕ),
    (∀ (G : Type) [Group G], Group.FG G → (∀ w ∈ W, ∀ φ : FreeGroup ℕ →* G, φ w = 1) →
      ⨅ k : ℕ, Subgroup.lowerCentralSeries (⊤ : Subgroup G) k = ⊥) ∧
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ (∀ w ∈ W, ∀ φ : FreeGroup ℕ →* G, φ w = 1) ∧
      ¬ Group.IsNilpotent G := by
  sorry

end OMA.S_mo_287867
