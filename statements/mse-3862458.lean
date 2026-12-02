import Mathlib

/-!
# Simplifying 1 - 1/(k+1) + 1/((k+1)(k+2)) to 1 - 1/(k+2)

The question asks how to rewrite `1 - 1/(k+1) + 1/((k+1)(k+2))` as `1 - 1/(k+2)`.
Formalized here: that equality in the rationals for every natural `k`.

Source: https://math.stackexchange.com/questions/3862458
-/

namespace OMA.S_mse_3862458

theorem main : ∀ k : ℕ, (1 : ℚ) - 1 / ((k : ℚ) + 1) + 1 / (((k : ℚ) + 1) * ((k : ℚ) + 2)) = 1 - 1 / ((k : ℚ) + 2) := by
  sorry

end OMA.S_mse_3862458
