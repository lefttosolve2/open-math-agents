import Mathlib

/-!
# If x = ab(1 + k)/(b + ka) and y = ab(1 + k)/(a + kb), then 1/x + 1/y = 1/a + 1/b

The question: eliminate the parameter `k` from `x = ab(1 + k)/(b + ka)` and `y = ab(1 + k)/(a + kb)` to get a relation between `x` and `y`. Stated with `a, b, 1 + k, b + ka, a + kb` all nonzero, so that `x` and `y` are defined and nonzero: the relation is `1/x + 1/y = 1/a + 1/b`, since `1/x + 1/y = ((b + ka) + (a + kb))/(ab(1 + k)) = (a + b)/(ab)`.

Source: https://math.stackexchange.com/questions/2853054
-/

namespace OMA.S_mse_2853054

theorem main : ∀ a b k x y : ℝ, a ≠ 0 → b ≠ 0 → 1 + k ≠ 0 → b + k * a ≠ 0 → a + k * b ≠ 0 → x = a * b * (1 + k) / (b + k * a) → y = a * b * (1 + k) / (a + k * b) → 1 / x + 1 / y = 1 / a + 1 / b := by
  sorry

end OMA.S_mse_2853054
