import Mathlib

/-!
# If |ax² + bx + c| ≤ 1 on [−1, 1] then |cx² + bx + a| ≤ 2 on [−1, 1]

The question asks: suppose `a, b, c` are real numbers such that `|ax² + bx + c| ≤ 1` for all `−1 ≤ x ≤ 1`; prove that `|cx² + bx + a| ≤ 2` for all `−1 ≤ x ≤ 1`.

Source: https://math.stackexchange.com/questions/2894525
-/

namespace OMA.S_mse_2894525

theorem main : ∀ a b c : ℝ, (∀ x : ℝ, -1 ≤ x → x ≤ 1 → |a * x ^ 2 + b * x + c| ≤ 1) → ∀ x : ℝ, -1 ≤ x → x ≤ 1 → |c * x ^ 2 + b * x + a| ≤ 2 := by
  sorry

end OMA.S_mse_2894525
