import Mathlib

/-!
# The system (x−1)²+(y+1)²=25, (x+5)²+(y+9)²=25, y=−3x/4−13/2 has exactly one solution

The question: prove the system `(x − 1)² + (y + 1)² = 25`, `(x + 5)² + (y + 9)² = 25`, `y = −(3/4)x − 13/2` has only one solution. Stated as unique existence of the real pair `(x, y)`, which is `(−2, −5)`. Substituting the line into the first circle gives `(25/16)(x + 2)² = 0`.

Source: https://math.stackexchange.com/questions/1486203
-/

namespace OMA.S_mse_1486203

theorem main : ∃! p : ℝ × ℝ, (p.1 - 1) ^ 2 + (p.2 + 1) ^ 2 = 25 ∧ (p.1 + 5) ^ 2 + (p.2 + 9) ^ 2 = 25 ∧ p.2 = -3 / 4 * p.1 - 13 / 2 := by
  sorry

end OMA.S_mse_1486203
