import Mathlib

/-!
# f : ℚ → ℚ with f(x+y) + f(x-y) = 2f(x) + 2f(y) are f(x) = cx²

The question: find all `f : ℚ → ℚ` with `f(x + y) + f(x - y) = 2f(x) + 2f(y)` for all rational `x, y`. Answer: exactly the functions `f(x) = cx²` with `c ∈ ℚ`.

Source: https://math.stackexchange.com/questions/940666
-/

namespace OMA.S_mse_940666

theorem main : ∀ f : ℚ → ℚ, (∀ x y : ℚ, f (x + y) + f (x - y) = 2 * f x + 2 * f y) ↔ ∃ c : ℚ, ∀ x : ℚ, f x = c * x ^ 2 := by
  sorry

end OMA.S_mse_940666
