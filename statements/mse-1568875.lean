import Mathlib

/-!
# n²/(n² + n + 1) → 1

The question: check an ε–proof that `lim n²/(n² + n + 1) = 1`. For `n ≥ 1` the term is `1/(1 + 1/n + (1/n)²)`, and `1/n → 0`.

Source: https://math.stackexchange.com/questions/1568875
-/

namespace OMA.S_mse_1568875

theorem main : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + n + 1)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_1568875
