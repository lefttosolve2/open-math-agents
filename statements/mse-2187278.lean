import Mathlib

/-!
# A continuous periodic function on ℝ has an absolute maximum and minimum

The question: let `f : ℝ → ℝ` be continuous with `f(x + p) = f(x)` for all `x`, for some `p > 0`. Show that `f` has an absolute maximum and an absolute minimum. On the compact interval `[0, p]` the function attains a maximum and a minimum, and periodicity moves every `x` into `[0, p)` without changing `f(x)`.

Source: https://math.stackexchange.com/questions/2187278
-/

namespace OMA.S_mse_2187278

theorem main : ∀ f : ℝ → ℝ, Continuous f → ∀ p : ℝ, 0 < p → (∀ x, f (x + p) = f x) → (∃ a, ∀ x, f x ≤ f a) ∧ (∃ b, ∀ x, f b ≤ f x) := by
  sorry

end OMA.S_mse_2187278
