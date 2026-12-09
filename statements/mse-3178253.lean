import Mathlib

/-!
# If f(x) = y and f(y) = x with x ≠ y, then f has a fixed point between x and y

The question: `a < b`, `f : [a, b] → [a, b]` continuous, `x ≠ y` in `[a, b]` with `f(x) = y` and `f(y) = x`; prove `f` has a fixed point in `(x, y)`. The interval is written `(min x y, max x y)`, since `x` may exceed `y`. For `x < y`, `g(t) = f(t) − t` has `g(x) = y − x > 0` and `g(y) = x − y < 0`, so `g` vanishes in `(x, y)` by the intermediate value theorem.

Source: https://math.stackexchange.com/questions/3178253
-/

namespace OMA.S_mse_3178253

theorem main : ∀ (a b : ℝ) (f : ℝ → ℝ), a < b → ContinuousOn f (Set.Icc a b) → Set.MapsTo f (Set.Icc a b) (Set.Icc a b) → ∀ x y : ℝ, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≠ y → f x = y → f y = x → ∃ c ∈ Set.Ioo (min x y) (max x y), f c = c := by
  sorry

end OMA.S_mse_3178253
