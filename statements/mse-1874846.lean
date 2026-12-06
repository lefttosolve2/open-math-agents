import Mathlib

/-!
# If g > 0 and f/g → L > 0 as x → ∞, then f(x) > 0 for all large x

The question: given `g(x) > 0` for all real `x` and `lim_{x→+∞} f(x)/g(x) = L > 0`, prove there is `N` with `f(x) > 0` for all `x > N`. Eventually `f/g > L/2 > 0`, and `f = (f/g)·g`.

Source: https://math.stackexchange.com/questions/1874846
-/

namespace OMA.S_mse_1874846

theorem main : ∀ (f g : ℝ → ℝ) (L : ℝ), (∀ x, 0 < g x) → 0 < L → Filter.Tendsto (fun x => f x / g x) Filter.atTop (nhds L) → ∃ N : ℝ, ∀ x > N, 0 < f x := by
  sorry

end OMA.S_mse_1874846
