import Mathlib

/-!
# If 1/a, 1/b, 1/c are in arithmetic progression then a/c = (a-b)/(b-c) and 2ac/(a+c) = b

The question asks: if `1/a, 1/b, 1/c` are consecutive terms of an arithmetic sequence, show `a/c = (a-b)/(b-c)` and `2ac/(a+c) = b`.
Formalized here for nonzero reals with `b ≠ c` and `a + c ≠ 0`, so that both quotients are defined; the progression condition is `2/b = 1/a + 1/c`.

Source: https://math.stackexchange.com/questions/1171373
-/

namespace OMA.S_mse_1171373

theorem main : ∀ a b c : ℝ, a ≠ 0 → b ≠ 0 → c ≠ 0 → b ≠ c → a + c ≠ 0 → 2 / b = 1 / a + 1 / c → a / c = (a - b) / (b - c) ∧ 2 * a * c / (a + c) = b := by
  sorry

end OMA.S_mse_1171373
