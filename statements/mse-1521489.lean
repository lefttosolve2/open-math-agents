import Mathlib

/-!
# If |ax² + bx + c| ≤ 1 on [−1, 1] then |c| ≤ 1, −1 ≤ a + c ≤ 1 and a² + b² + c² ≤ 5

The question asks: `a`, `b`, `c` are real numbers such that `|ax² + bx + c| ≤ 1` for all `x ∈ [−1, 1]`; prove that `|c| ≤ 1`, that `−1 ≤ a + c ≤ 1`, and deduce that `a² + b² + c² ≤ 5`.

Source: https://math.stackexchange.com/questions/1521489
-/

namespace OMA.S_mse_1521489

theorem main : ∀ a b c : ℝ, (∀ x : ℝ, -1 ≤ x → x ≤ 1 → |a * x ^ 2 + b * x + c| ≤ 1) → |c| ≤ 1 ∧ -1 ≤ a + c ∧ a + c ≤ 1 ∧ a ^ 2 + b ^ 2 + c ^ 2 ≤ 5 := by
  sorry

end OMA.S_mse_1521489
