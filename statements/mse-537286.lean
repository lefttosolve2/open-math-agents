import Mathlib

/-!
# If n is a perfect square then n + 2 is not a perfect square

The question asks to prove: if `n` is a perfect square, then `n + 2` is not a perfect square.
Formalized here for natural `n`, with `IsSquare`.

Source: https://math.stackexchange.com/questions/537286
-/

namespace OMA.S_mse_537286

theorem main : ∀ n : ℕ, IsSquare n → ¬ IsSquare (n + 2) := by
  sorry

end OMA.S_mse_537286
