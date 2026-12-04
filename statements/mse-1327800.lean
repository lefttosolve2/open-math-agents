import Mathlib

/-!
# Continuously differentiable functions do not form an integral domain

The question asks whether two continuously differentiable real functions `f`, `g` on `[a, b]` with `f(x) g(x) = 0` for every `x` in `[a, b]` must each be the zero function.
Formalized here as the answer "no": for every `a < b` there are `C^1` functions `f, g : ℝ → ℝ` whose product vanishes on `[a, b]` while neither vanishes identically on `[a, b]`.

Source: https://math.stackexchange.com/questions/1327800
-/

namespace OMA.S_mse_1327800

theorem main : ∀ a b : ℝ, a < b → ∃ f g : ℝ → ℝ, ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ (∀ x ∈ Set.Icc a b, f x * g x = 0) ∧ (∃ x ∈ Set.Icc a b, f x ≠ 0) ∧ (∃ x ∈ Set.Icc a b, g x ≠ 0) := by
  sorry

end OMA.S_mse_1327800
