import Mathlib

/-!
# (2n + 1)/(2n + 2) ≤ √(n + 1)/√(n + 2) for n ≥ 1

The question asks how to show `(2n + 1)/(2n + 2) ≤ √(n + 1)/√(n + 2)` for `n ≥ 1`.
Formalized here for natural `n ≥ 1` with real square roots.

Source: https://math.stackexchange.com/questions/4538193
-/

namespace OMA.S_mse_4538193

theorem main : ∀ n : ℕ, 1 ≤ n → (2 * n + 1 : ℝ) / (2 * n + 2) ≤ Real.sqrt (n + 1) / Real.sqrt (n + 2) := by
  sorry

end OMA.S_mse_4538193
