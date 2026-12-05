import Mathlib

/-!
# Strictly concave increasing f with f(0) = 0 has a/b < f(a)/f(b) for 0 < a < b

The question: `f : ℝ₊ → ℝ₊` is continuous, strictly concave, strictly increasing, and `f(0) = 0`; for `0 < a < b`, show `a/b < f(a)/f(b)`. Stated for `f : ℝ → ℝ` strictly concave and strictly increasing on `[0, ∞)` with `f(0) = 0` (continuity is not needed). Writing `a = (a/b)·b + (1 − a/b)·0`, strict concavity gives `f(a) > (a/b) f(b)`, and `f(b) > f(0) = 0`.

Source: https://math.stackexchange.com/questions/682646
-/

namespace OMA.S_mse_682646

theorem main : ∀ f : ℝ → ℝ, StrictConcaveOn ℝ (Set.Ici 0) f → StrictMonoOn f (Set.Ici 0) → f 0 = 0 → ∀ a b : ℝ, 0 < a → a < b → a / b < f a / f b := by
  sorry

end OMA.S_mse_682646
