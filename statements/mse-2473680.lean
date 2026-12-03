import Mathlib

/-!
# a^(1/n) converges to 1

The question asks how to show that `a^(1/n) → 1` as `n → ∞`.
Formalized here: for real `a > 0`, `a ^ (1/n) → 1` with real powers.

Source: https://math.stackexchange.com/questions/2473680
-/

namespace OMA.S_mse_2473680

theorem main : ∀ a : ℝ, 0 < a → Filter.Tendsto (fun n : ℕ => a ^ ((1 : ℝ) / n)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_2473680
