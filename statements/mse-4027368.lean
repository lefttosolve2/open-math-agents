import Mathlib

/-!
# If |ax² + bx + c| ≤ 1 on [−1, 1] then |2aα + b| ≤ 4 for |α| < 1

The question asks: let `p(x) = ax² + bx + c` be a real polynomial such that `|p(α)| ≤ 1` for `|α| ≤ 1`; prove that `|2aα + b| ≤ 4` for `|α| < 1`.

Source: https://math.stackexchange.com/questions/4027368
-/

namespace OMA.S_mse_4027368

theorem main : ∀ a b c : ℝ, (∀ x : ℝ, |x| ≤ 1 → |a * x ^ 2 + b * x + c| ≤ 1) → ∀ α : ℝ, |α| < 1 → |2 * a * α + b| ≤ 4 := by
  sorry

end OMA.S_mse_4027368
