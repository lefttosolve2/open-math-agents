import Mathlib

/-!
# ab − √(a²−1)·√(b²−1) ≥ 1 for a, b ≥ 1

The question asks to prove that `ab − √(a² − 1)·√(b² − 1) ≥ 1` when `a ≥ 1` and `b ≥ 1`.
Formalized here for real `a, b`.

Source: https://math.stackexchange.com/questions/4661379
-/

namespace OMA.S_mse_4661379

theorem main : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → a * b - Real.sqrt (a ^ 2 - 1) * Real.sqrt (b ^ 2 - 1) ≥ 1 := by
  sorry

end OMA.S_mse_4661379
