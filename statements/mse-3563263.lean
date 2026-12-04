import Mathlib

/-!
# A positively homogeneous function is convex iff it is subadditive

The question asks to show that a homogeneous function (`f(cx) = c f(x)`) with `f(0) = 0` is convex if and only if it is subadditive (the question also assumes `f` non-decreasing).
Formalized here on any real vector space, with homogeneity for `c > 0` and `f 0 = 0`: `f` is convex on the whole space iff `f (x + y) ≤ f x + f y` for all `x, y`. The monotonicity hypothesis is not needed.

Source: https://math.stackexchange.com/questions/3563263
-/

namespace OMA.S_mse_3563263

theorem main : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (f : E → ℝ), (∀ c : ℝ, 0 < c → ∀ x : E, f (c • x) = c * f x) → f 0 = 0 → (ConvexOn ℝ Set.univ f ↔ ∀ x y : E, f (x + y) ≤ f x + f y) := by
  sorry

end OMA.S_mse_3563263
