import Mathlib

/-!
# f(x, 0) = 2^x, f(x, y) = 0 for x < y, f(x, y) = 2(f(x-1, y-1) + f(x-1, y)): f(x, y) = 2^x C(x, y)

The question defines `f : ℕ × ℕ → ℕ` by `f(x, y) = 0` if `x < y`, `2^x` if `y = 0`, and `2(f(x-1, y-1) + f(x-1, y))` otherwise, and asks to prove `f(x, y) = 2^x · C(x, y)`.

Source: https://math.stackexchange.com/questions/3503312
-/

namespace OMA.S_mse_3503312

theorem main : ∀ f : ℕ → ℕ → ℕ, (∀ x y, x < y → f x y = 0) → (∀ x, f x 0 = 2 ^ x) → (∀ x y, y ≤ x → 0 < y → f x y = 2 * (f (x - 1) (y - 1) + f (x - 1) y)) → ∀ x y, f x y = 2 ^ x * x.choose y := by
  sorry

end OMA.S_mse_3503312
