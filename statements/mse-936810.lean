import Mathlib

/-!
# n/(n+1) < (n+1)/(n+2)

The question asks to prove `n/(n+1) < (n+1)/(n+2)`, starting from the base case `n = 0`.
Formalized here for every natural `n`, with real division.

Source: https://math.stackexchange.com/questions/936810
-/

namespace OMA.S_mse_936810

theorem main : ∀ n : ℕ, (n : ℝ) / (n + 1) < ((n : ℝ) + 1) / (n + 2) := by
  sorry

end OMA.S_mse_936810
