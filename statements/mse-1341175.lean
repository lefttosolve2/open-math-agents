import Mathlib

/-!
# If (b−c)/a + (a+c)/b + (a−b)/c = 1 and a − b + c ≠ 0, then 1/a = 1/b + 1/c

The question: if `(b − c)/a + (a + c)/b + (a − b)/c = 1` and `a − b + c ≠ 0`, prove `1/a = 1/b + 1/c`. Stated for nonzero reals `a, b, c` (needed for the fractions). Clearing denominators gives `(a − b + c)(ab + ac − bc) = 0`, so `ab + ac = bc`, which is `1/a = 1/b + 1/c`.

Source: https://math.stackexchange.com/questions/1341175
-/

namespace OMA.S_mse_1341175

theorem main : ∀ a b c : ℝ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a - b + c ≠ 0 → (b - c) / a + (a + c) / b + (a - b) / c = 1 → 1 / a = 1 / b + 1 / c := by
  sorry

end OMA.S_mse_1341175
