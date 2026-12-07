import Mathlib

/-!
# If f > 0 and f(x) + 1/f(x) → 2 as x → 0, then f(x) → 1 and f is bounded near 0

The question: `f` is a positive function with `lim_{x→0} (f(x) + 1/f(x)) = 2`; prove `lim_{x→0} f(x) = 1` and that `f` is bounded on a neighbourhood of `0`. Limits are taken over `x ≠ 0`, and `f` is positive on all of `ℝ`. With `g = f + 1/f − 2 = (f − 1)²/f`: eventually `g < 1/2`, which forces `f < 2`, so `(f − 1)² = f g ≤ 2g` and `|f − 1| ≤ √(2g) → 0`.

Source: https://math.stackexchange.com/questions/3490792
-/

namespace OMA.S_mse_3490792

theorem main : ∀ f : ℝ → ℝ, (∀ x, 0 < f x) → Filter.Tendsto (fun x => f x + 1 / f x) (nhdsWithin 0 {0}ᶜ) (nhds 2) → Filter.Tendsto f (nhdsWithin 0 {0}ᶜ) (nhds 1) ∧ ∃ δ > 0, ∃ M : ℝ, ∀ x : ℝ, 0 < |x| → |x| < δ → |f x| ≤ M := by
  sorry

end OMA.S_mse_3490792
