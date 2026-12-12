import Mathlib

/-!
# If lim_{x→0} f(x) exists, then lim_{x→0} f(x²) exists

The question: show that if `lim_{x→0} f(x)` exists then `lim_{x→0} f(x²)` exists. Limits are taken over `x ≠ 0`. `x ↦ x²` tends to `0` and sends `x ≠ 0` to `x² ≠ 0`, so it maps the punctured neighbourhood filter of `0` into itself.

Source: https://math.stackexchange.com/questions/3406170
-/

namespace OMA.S_mse_3406170

theorem main : ∀ f : ℝ → ℝ, (∃ l : ℝ, Filter.Tendsto f (nhdsWithin 0 {0}ᶜ) (nhds l)) → ∃ l : ℝ, Filter.Tendsto (fun x => f (x ^ 2)) (nhdsWithin 0 {0}ᶜ) (nhds l) := by
  sorry

end OMA.S_mse_3406170
