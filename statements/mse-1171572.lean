import Mathlib

/-!
# The recursion x₁ = x₂ = 1, xₙ₊₁ = xₙ − xₙ₋₁/n sums to e

The question: let `x₁ = x₂ = 1` and `xₙ₊₁ = xₙ − (1/n)·xₙ₋₁` for `n ≥ 2`; prove or disprove that `∑_{i ≥ 1} xᵢ = e`. Proved: by induction `xₙ₊₁ = 1/n!` (the step is `1/(n − 1)! − 1/(n·(n − 2)!) = 1/n!`), so the series is `∑_{n ≥ 0} 1/n! = e`. Stated as a `HasSum` of `i ↦ x (i + 1)`.

Source: https://math.stackexchange.com/questions/1171572
-/

namespace OMA.S_mse_1171572

theorem main : ∀ x : ℕ → ℝ, x 1 = 1 → x 2 = 1 → (∀ n : ℕ, 2 ≤ n → x (n + 1) = x n - x (n - 1) / n) → HasSum (fun i : ℕ => x (i + 1)) (Real.exp 1) := by
  sorry

end OMA.S_mse_1171572
