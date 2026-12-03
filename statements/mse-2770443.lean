import Mathlib

/-!
# A propositional tautology with a biconditional

The proposition `[(r ∨ p) → (r ∨ q)] ↔ [r ∨ (p → q)]` is a tautology.

Source: https://math.stackexchange.com/questions/2770443
-/

namespace OMA.S_mse_2770443

theorem main : ∀ p q r : Prop, ((r ∨ p) → (r ∨ q)) ↔ (r ∨ (p → q)) := by
  sorry

end OMA.S_mse_2770443
