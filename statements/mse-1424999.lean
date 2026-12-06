import Mathlib

/-!
# If f(a) = f(b) = 0 then k f(x) + f′(x) = 0 for some x ∈ (a, b)

The question: if `f` is differentiable on `[a, b]` and `f(a) = f(b) = 0`, then for any real `k` there is `x ∈ (a, b)` with `k f(x) + f′(x) = 0`. Stated with the usual Rolle hypotheses (continuous on `[a, b]`, derivative `f′` on `(a, b)`), which the question's hypothesis implies. Apply Rolle to `g(x) = e^{kx} f(x)`: `g′(x) = e^{kx}(k f(x) + f′(x))` and `e^{kx} > 0`.

Source: https://math.stackexchange.com/questions/1424999
-/

namespace OMA.S_mse_1424999

theorem main : ∀ (f f' : ℝ → ℝ) (a b k : ℝ), a < b → ContinuousOn f (Set.Icc a b) → (∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) → f a = 0 → f b = 0 → ∃ x ∈ Set.Ioo a b, k * f x + f' x = 0 := by
  sorry

end OMA.S_mse_1424999
