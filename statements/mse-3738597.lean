import Mathlib

/-!
# 100^100 versus sqrt(99^99 · 101^101)

The question asks which is bigger, `100^100` or `√(99^99 · 101^101)`. The square root is bigger.
Formalized here: `100^100 < √(99^99 · 101^101)`.

Source: https://math.stackexchange.com/questions/3738597
-/

namespace OMA.S_mse_3738597

theorem main : (100 : ℝ) ^ 100 < Real.sqrt (99 ^ 99 * 101 ^ 101) := by
  sorry

end OMA.S_mse_3738597
