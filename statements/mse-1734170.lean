import Mathlib

/-!
# A continuous additive function R → R is linear

The question asks to show that a continuous `f` with `f(x+y) = f(x) + f(y)` has the form `f(x) = cx`.
Formalized here: there is a real `c` with `f x = c * x` for all `x`.

Source: https://math.stackexchange.com/questions/1734170
-/

namespace OMA.S_mse_1734170

theorem main : ∀ f : ℝ → ℝ, Continuous f → (∀ x y : ℝ, f (x + y) = f x + f y) → ∃ c : ℝ, ∀ x : ℝ, f x = c * x := by
  sorry

end OMA.S_mse_1734170
