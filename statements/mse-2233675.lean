import Mathlib

/-!
# f(x) = f(2x - 1) with f continuous at 1 forces f constant

The question: `f : ℝ → ℝ` satisfies `f(x) = f(2x - 1)` for all real `x` and is continuous at `x = 1`. Must `f` be constant? Answer: yes, `f(x) = f(1)` for every `x`.

Source: https://math.stackexchange.com/questions/2233675
-/

namespace OMA.S_mse_2233675

theorem main : ∀ f : ℝ → ℝ, (∀ x, f x = f (2 * x - 1)) → ContinuousAt f 1 → ∀ x, f x = f 1 := by
  sorry

end OMA.S_mse_2233675
