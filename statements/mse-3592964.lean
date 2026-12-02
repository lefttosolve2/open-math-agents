import Mathlib

/-!
# Symmetry about x = 2 and x = 4 gives period 4

The question asks what follows from `f(2 − x) = f(2 + x)` and `f(4 − x) = f(4 + x)` for all real `x`.
Formalized here: these two symmetries imply `f (x + 4) = f x` for all `x`.

Source: https://math.stackexchange.com/questions/3592964
-/

namespace OMA.S_mse_3592964

theorem main : ∀ f : ℝ → ℝ, (∀ x, f (2 - x) = f (2 + x)) → (∀ x, f (4 - x) = f (4 + x)) → ∀ x, f (x + 4) = f x := by
  sorry

end OMA.S_mse_3592964
