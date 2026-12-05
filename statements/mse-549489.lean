import Mathlib

/-!
# Not every element of every group is a square

The question: prove or disprove that for every `x ∈ G` there is `y ∈ G` with `x = y²`, for a group `G`. It is false: in the symmetric group on two letters, the transposition is not a square, since every square there is the identity.

Source: https://math.stackexchange.com/questions/549489
-/

namespace OMA.S_mse_549489

theorem main : ¬ ∀ (G : Type) [Group G] (x : G), ∃ y : G, x = y ^ 2 := by
  sorry

end OMA.S_mse_549489
