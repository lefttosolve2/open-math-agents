import Mathlib

/-!
# sqrt(n+1) - sqrt(n) < 1/(2 sqrt n)

The question asks for a proof that `√(n+1) - √n < 1/(2√n)`.
Formalized here: that inequality for every positive real `x` in place of `n`.

Source: https://math.stackexchange.com/questions/2243976
-/

namespace OMA.S_mse_2243976

theorem main : ∀ x : ℝ, 0 < x → Real.sqrt (x + 1) - Real.sqrt x < 1 / (2 * Real.sqrt x) := by
  sorry

end OMA.S_mse_2243976
