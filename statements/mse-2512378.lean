import Mathlib

/-!
# If f is continuous, f → a at +∞ and f → b at −∞ with a < b, then f takes every value in (a, b)

The question: let `lim_{x→∞} f(x) = a`, `lim_{x→−∞} f(x) = b` with `a < b`, and `f` continuous on `ℝ`; show that for any `a < c < b` there is `x` with `f(x) = c`. Some `x₁` has `f(x₁) < c` and some `x₂` has `f(x₂) > c`; the intermediate value theorem on the interval between them gives the point.

Source: https://math.stackexchange.com/questions/2512378
-/

namespace OMA.S_mse_2512378

theorem main : ∀ (f : ℝ → ℝ) (a b c : ℝ), Continuous f → Filter.Tendsto f Filter.atTop (nhds a) → Filter.Tendsto f Filter.atBot (nhds b) → a < c → c < b → ∃ x, f x = c := by
  sorry

end OMA.S_mse_2512378
