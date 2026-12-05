import Mathlib

/-!
# a² + b² + c² ≤ a²b + b²c + c²a + 1 for a, b, c ∈ [0, 1]

The question asks to prove `a² + b² + c² ≤ a²b + b²c + c²a + 1` for all `a, b, c ∈ [0, 1]`.

Source: https://math.stackexchange.com/questions/270610
-/

namespace OMA.S_mse_270610

theorem main : ∀ a b c : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → c ∈ Set.Icc (0 : ℝ) 1 → a ^ 2 + b ^ 2 + c ^ 2 ≤ a ^ 2 * b + b ^ 2 * c + c ^ 2 * a + 1 := by
  sorry

end OMA.S_mse_270610
