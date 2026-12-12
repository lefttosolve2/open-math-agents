import Mathlib

/-!
# (x+1)(x+2)(x+3)(x+4) + 1 is a perfect square

The question asks how to factor `(x+1)(x+2)(x+3)(x+4) + 1`.
Formalized here: it equals `(x² + 5x + 5)²`.

Source: https://math.stackexchange.com/questions/908742
-/

namespace OMA.S_mse_908742

theorem main : ∀ x : ℝ, (x + 1) * (x + 2) * (x + 3) * (x + 4) + 1 = (x ^ 2 + 5 * x + 5) ^ 2 := by
  sorry

end OMA.S_mse_908742
