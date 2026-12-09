import Mathlib

/-!
# No integers a, b with a² + b² = 1234567

The question asks to prove that there do not exist integers `a` and `b` such that `a² + b² = 1234567`.

Source: https://math.stackexchange.com/questions/966517
-/

namespace OMA.S_mse_966517

theorem main : ¬ ∃ a b : ℤ, a ^ 2 + b ^ 2 = 1234567 := by
  sorry

end OMA.S_mse_966517
