import Mathlib

/-!
# (x+1)^3 - (x-1)^3 = 6x² + 2

The question asks for a fast way to compute `(x+1)^3 - (x-1)^3`.
Formalized here as the identity `(x+1)^3 - (x-1)^3 = 6x^2 + 2` for real `x`.

Source: https://math.stackexchange.com/questions/3375361
-/

namespace OMA.S_mse_3375361

theorem main : ∀ x : ℝ, (x + 1) ^ 3 - (x - 1) ^ 3 = 6 * x ^ 2 + 2 := by
  sorry

end OMA.S_mse_3375361
