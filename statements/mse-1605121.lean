import Mathlib

/-!
# H ∩ K has finite index

The question asks: to prove that `H ∩ K` has finite index when `H` and `K` do.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/1605121
-/

namespace OMA.S_mse_1605121

theorem main : ∀ (G : Type) [Group G] (H K : Subgroup G) [H.FiniteIndex] [K.FiniteIndex], (H ⊓ K).FiniteIndex := by
  sorry

end OMA.S_mse_1605121
