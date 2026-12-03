import Mathlib

/-!
# If a <= b1 for every b1 > b then a <= b

The question asks about the contrapositive of: for reals `a b`, if `a ≤ b₁` for every `b₁ > b`, then `a ≤ b`.
Formalized here: the statement itself, for all real `a b`.

Source: https://math.stackexchange.com/questions/2633788
-/

namespace OMA.S_mse_2633788

theorem main : ∀ a b : ℝ, (∀ b1 : ℝ, b1 > b → a ≤ b1) → a ≤ b := by
  sorry

end OMA.S_mse_2633788
