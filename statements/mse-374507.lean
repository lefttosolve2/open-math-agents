import Mathlib

/-!
# A continuous f with f(x) = f(2x) for all real x is constant

The question: if a continuous `f : ℝ → ℝ` satisfies `f(x) = f(2x)` for all real `x`, must `f` be constant? Yes. By induction `f(x) = f(x/2ⁿ)`, and `x/2ⁿ → 0`, so continuity at `0` gives `f(x) = f(0)` for every `x`.

Source: https://math.stackexchange.com/questions/374507
-/

namespace OMA.S_mse_374507

theorem main : ∀ f : ℝ → ℝ, Continuous f → (∀ x, f x = f (2 * x)) → ∀ x y, f x = f y := by
  sorry

end OMA.S_mse_374507
