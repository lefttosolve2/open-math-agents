import Mathlib

/-!
# min of ab + bc + ca on a² + b² + c² = 1 is −1/2

The question: let `a, b, c ∈ ℝ` with `a² + b² + c² = 1`. What is the minimum value of `ab + bc + ac`? Answer: `−1/2` (attained at `a = √2/2`, `b = −√2/2`, `c = 0`).

Source: https://math.stackexchange.com/questions/1259372
-/

namespace OMA.S_mse_1259372

theorem main : (∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 1 → -1 / 2 ≤ a * b + b * c + a * c) ∧ ∃ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 1 ∧ a * b + b * c + a * c = -1 / 2 := by
  sorry

end OMA.S_mse_1259372
