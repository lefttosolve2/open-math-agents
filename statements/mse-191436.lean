import Mathlib

/-!
# abc = 1 implies ab² + bc² + ca² ≥ a + b + c

The question: let `a, b, c` be positive reals with `abc = 1`. Prove `ab² + bc² + ca² ≥ a + b + c`.

Source: https://math.stackexchange.com/questions/191436
-/

namespace OMA.S_mse_191436

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a * b * c = 1 → a + b + c ≤ a * b ^ 2 + b * c ^ 2 + c * a ^ 2 := by
  sorry

end OMA.S_mse_191436
