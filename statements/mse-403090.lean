import Mathlib

/-!
# n ≥ sqrt(n+1) + sqrt(n) for n ≥ 5

The question asks how to show `n ≥ √(n+1) + √n`, true for `n ≥ 5`.
Formalized here: for natural `n ≥ 5`, `√(n+1) + √n ≤ n`.

Source: https://math.stackexchange.com/questions/403090
-/

namespace OMA.S_mse_403090

theorem main : ∀ n : ℕ, 5 ≤ n → Real.sqrt ((n : ℝ) + 1) + Real.sqrt (n : ℝ) ≤ n := by
  sorry

end OMA.S_mse_403090
