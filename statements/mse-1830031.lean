import Mathlib

/-!
# |a| + |b| + |c| ≤ 17 when |ax^2 + bx + c| ≤ 1 on [0, 1]

The question asks: let `ax^2 + bx + c` be a real quadratic with `|ax^2 + bx + c| ≤ 1` for `0 ≤ x ≤ 1`. Prove `|a| + |b| + |c| ≤ 17`.

Source: https://math.stackexchange.com/questions/1830031
-/

namespace OMA.S_mse_1830031

theorem main : ∀ a b c : ℝ, (∀ x : ℝ, 0 ≤ x → x ≤ 1 → |a * x ^ 2 + b * x + c| ≤ 1) → |a| + |b| + |c| ≤ 17 := by
  sorry

end OMA.S_mse_1830031
