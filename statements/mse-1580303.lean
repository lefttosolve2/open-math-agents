import Mathlib

/-!
# Telescoping sum 1/(1·2) + … + 1/(n(n+1))

The question asks: to prove `1/(1·2) + … + 1/(n(n+1)) = n/(n+1)` by induction.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/1580303
-/

namespace OMA.S_mse_1580303

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 : ℚ) / (((k : ℚ) + 1) * ((k : ℚ) + 2)) = (n : ℚ) / ((n : ℚ) + 1) := by
  sorry

end OMA.S_mse_1580303
