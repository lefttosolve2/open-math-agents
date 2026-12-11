import Mathlib

/-!
# f monic quadratic with f(f(x) + x) = f(x)(x² + 786x + 439) gives f(3) = 2015

The question: `f` is a quadratic polynomial with leading coefficient `1` and `f(f(x) + x) = f(x)(x² + 786x + 439)` for all real `x`; find `f(3)`. Answer: `2015` (`f(x) = x² + 784x - 346`). The quadratic is written as `f(x) = x² + bx + c`.

Source: https://math.stackexchange.com/questions/1856052
-/

namespace OMA.S_mse_1856052

theorem main : ∀ f : ℝ → ℝ, ∀ b c : ℝ, (∀ x, f x = x ^ 2 + b * x + c) → (∀ x, f (f x + x) = f x * (x ^ 2 + 786 * x + 439)) → f 3 = 2015 := by
  sorry

end OMA.S_mse_1856052
