import Mathlib

/-!
# √(n² + a²)/n → 1

The question: prove with the ε–N definition that `lim √(n² + a²)/n = 1`. Stated as a limit for any real constant `a`. For `n ≥ 1` the term equals `√(1 + a²/n²)`, and `1/n → 0`.

Source: https://math.stackexchange.com/questions/4400204
-/

namespace OMA.S_mse_4400204

theorem main : ∀ a : ℝ, Filter.Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) ^ 2 + a ^ 2) / n) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_4400204
