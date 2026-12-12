import Mathlib

/-!
# The only real solution of √(3 − √(3 + x)) = x is x = 1

The question: solve `√(3 − √(3 + x)) = x` over `ℝ`. The only solution is `x = 1`. A solution has `x ≥ 0` and `3 − √(3 + x) ≥ 0`, so `√(3 + x) = 3 − x²`, and squaring gives `x⁴ − 6x² − x + 6 = (x² − x − 3)(x − 1)(x + 2) = 0`; the root of `x² − x − 3` with `x ≥ 0` has `x² > 3`, which `3 − x² ≥ 0` rules out.

Source: https://math.stackexchange.com/questions/311856
-/

namespace OMA.S_mse_311856

theorem main : ∀ x : ℝ, Real.sqrt (3 - Real.sqrt (3 + x)) = x ↔ x = 1 := by
  sorry

end OMA.S_mse_311856
