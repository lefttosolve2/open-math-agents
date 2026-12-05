import Mathlib

/-!
# If f(x) = ax² + bx + c has f(−1), f(0), f(1) ∈ [−1, 1], then |f(x)| ≤ 3/2 on [−1, 1]

The question: let `f(x) = ax² + bx + c` with real `a, b, c`, and suppose `f(−1), f(0), f(1) ∈ [−1, 1]`. Prove that `|f(x)| ≤ 3/2` for all `x ∈ [−1, 1]`. By interpolation, `f(x) = f(−1)·x(x−1)/2 + f(0)·(1 − x²) + f(1)·x(x+1)/2`, so `|f(x)| ≤ |x(x−1)/2| + |1 − x²| + |x(x+1)/2| = 1 + |x| − x² ≤ 5/4`.

Source: https://math.stackexchange.com/questions/774069
-/

namespace OMA.S_mse_774069

theorem main : ∀ a b c : ℝ, |a - b + c| ≤ 1 → |c| ≤ 1 → |a + b + c| ≤ 1 → ∀ x ∈ Set.Icc (-1 : ℝ) 1, |a * x ^ 2 + b * x + c| ≤ 3 / 2 := by
  sorry

end OMA.S_mse_774069
