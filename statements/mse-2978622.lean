import Mathlib

/-!
# If f(a) = g(a) and f′ > g′ on (a, b), then f > g on (a, b)

The question: `f` and `g` are differentiable on an open interval containing `a < b`; if `f(a) = g(a)` and `f′ > g′` on `(a, b)`, prove `f > g` on `(a, b)`. Stated with derivatives `f′`, `g′` at every point of `[a, b]`. The mean value theorem for `f − g` on `[a, x]` gives `f(x) − g(x) = (f′(c) − g′(c))(x − a) > 0`.

Source: https://math.stackexchange.com/questions/2978622
-/

namespace OMA.S_mse_2978622

theorem main : ∀ (f g f' g' : ℝ → ℝ) (a b : ℝ), a < b → (∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) → (∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x) → f a = g a → (∀ x ∈ Set.Ioo a b, g' x < f' x) → ∀ x ∈ Set.Ioo a b, g x < f x := by
  sorry

end OMA.S_mse_2978622
