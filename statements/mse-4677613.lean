import Mathlib

/-!
# If a ≤ x for every x > b, then a ≤ b

The question asks for a proof that if `a ≤ x` for every `x > b`, then `a ≤ b`.
Formalized here: the implication for real `a, b`.

Source: https://math.stackexchange.com/questions/4677613
-/

namespace OMA.S_mse_4677613

theorem main : ∀ a b : ℝ, (∀ x : ℝ, b < x → a ≤ x) → a ≤ b := by
  sorry

end OMA.S_mse_4677613
