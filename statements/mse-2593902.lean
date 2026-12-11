import Mathlib

/-!
# f(x+1) = f(x) + f(1), f(2) = 1 forces f(5) = 5/2 but not f(x) = x/2

The question: a function `f` of a real variable satisfies `f(x + 1) = f(x) + f(1)` for all `x` and `f(2) = 1`. Determine `f(5)`; is `f` just `f(x) = x/2`?
Formalized answer: every such `f` has `f(5) = 5/2`, and some such `f` (here `x ↦ ⌊x⌋/2`) is not `x ↦ x/2`.

Source: https://math.stackexchange.com/questions/2593902
-/

namespace OMA.S_mse_2593902

theorem main : (∀ f : ℝ → ℝ, (∀ x, f (x + 1) = f x + f 1) → f 2 = 1 → f 5 = 5 / 2) ∧ (∃ f : ℝ → ℝ, (∀ x, f (x + 1) = f x + f 1) ∧ f 2 = 1 ∧ ¬ ∀ x, f x = x / 2) := by
  sorry

end OMA.S_mse_2593902
