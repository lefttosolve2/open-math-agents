import Mathlib

/-!
# A nontrivial function with f(ab) = f(a) + f(b)

The question asks whether a function `f : (0, ∞) → R` with `f(ab) = f(a) + f(b)` exists (besides the zero function).
Formalized here: there is `f` with `f(ab) = f(a) + f(b)` for positive `a, b` and some positive `x` with `f x ≠ 0` (the logarithm).

Source: https://math.stackexchange.com/questions/3450222
-/

namespace OMA.S_mse_3450222

theorem main : ∃ f : ℝ → ℝ, (∀ a b : ℝ, 0 < a → 0 < b → f (a * b) = f a + f b) ∧ ∃ x : ℝ, 0 < x ∧ f x ≠ 0 := by
  sorry

end OMA.S_mse_3450222
