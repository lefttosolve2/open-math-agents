import Mathlib

/-!
# √1001 + √999 < 2√1000

The question: without a calculator, which is larger, `√1001 + √999` or `2√1000`? Stated: `√1001 + √999 < 2√1000`. Squaring, `(√1001 + √999)² = 2000 + 2√1001·√999 < 4000 = (2√1000)²`, because `2√1001·√999 < 1001 + 999` as `√1001 ≠ √999`.

Source: https://math.stackexchange.com/questions/394648
-/

namespace OMA.S_mse_394648

theorem main : Real.sqrt 1001 + Real.sqrt 999 < 2 * Real.sqrt 1000 := by
  sorry

end OMA.S_mse_394648
