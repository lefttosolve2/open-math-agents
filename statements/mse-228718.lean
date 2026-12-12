import Mathlib

/-!
# f(x) ≤ f(f(x)) for all x does not imply x ≤ f(x)

The question asks whether `f(x) ≤ f(f(x))` for all `x` implies `x ≤ f(x)`.
Formalized here as the negation for functions `ℝ → ℝ` (it fails for `f x = -|x|`).

Source: https://math.stackexchange.com/questions/228718
-/

namespace OMA.S_mse_228718

theorem main : ¬ ∀ f : ℝ → ℝ, (∀ x, f x ≤ f (f x)) → ∀ x, x ≤ f x := by
  sorry

end OMA.S_mse_228718
