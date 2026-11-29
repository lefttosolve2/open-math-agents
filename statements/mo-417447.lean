import Mathlib

/-!
# First Betti number of finitely non-co-Hopfian groups

Source: https://mathoverflow.net/questions/417447
Problem posted on MathOverflow (CC BY-SA 4.0).

Let `G` be a finitely generated group with an injective endomorphism `i : G → G` whose image
has finite index greater than `1`. Is the first Betti number `b₁(G)` (the rank of the free part
of the abelianization of `G`) always positive?

The answer is no: the infinite dihedral group `⟨x, z | x² = 1, xzx⁻¹ = z⁻¹⟩` has finite
abelianization, and `x ↦ x`, `z ↦ z²` is an injective endomorphism whose image has index `2`
(a comment on the MathOverflow thread).

Conventions: `b₁(G)` is `Module.finrank ℤ` of the additive abelianization of `G`, which for a
finitely generated group is the rank of the free part of `G/[G,G]`; an index is a natural
number, `0` meaning infinite index.
-/

namespace OMA.S_mo_417447

/-- The first Betti number: the rank of the abelianization of `G` over `ℤ`. -/
noncomputable def b₁ (G : Type) [Group G] : ℕ :=
  Module.finrank ℤ (Additive (Abelianization G))

/-- Finitely generated, finitely non-co-Hopfian groups can have `b₁ = 0`. -/
theorem main : ¬ ∀ (G : Type) [Group G], Group.FG G →
    (∃ i : G →* G, Function.Injective i ∧ i.range.index ≠ 0 ∧ 1 < i.range.index) →
    0 < b₁ G := by
  sorry

end OMA.S_mo_417447
