import Mathlib

/-!
# sum_{i=0}^n (3/2)^i = 2 (3/2)^(n+1) - 2

The question asks to prove, disprove or give a counterexample to `sum_{i=0}^n (3/2)^i = 2 (3/2)^(n+1) - 2`.
The identity is true; formalized here for every natural `n`, with real values.

Source: https://math.stackexchange.com/questions/712707
-/

namespace OMA.S_mse_712707

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), ((3 : ℝ) / 2) ^ i = 2 * ((3 : ℝ) / 2) ^ (n + 1) - 2 := by
  sorry

end OMA.S_mse_712707
