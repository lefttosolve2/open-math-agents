import Mathlib

/-!
# Simplifying a nested fraction in x

The question asks to simplify `(x/(1-x) + (1+x)/x) / ((1-x)/x + x/(1+x))`; it equals `(1+x)/(1-x)`.
Formalized here: for real `x` with `x ≠ 0, 1, -1`.

Source: https://math.stackexchange.com/questions/1954425
-/

namespace OMA.S_mse_1954425

theorem main : ∀ x : ℝ, x ≠ 0 → x ≠ 1 → x ≠ -1 → (x / (1 - x) + (1 + x) / x) / ((1 - x) / x + x / (1 + x)) = (1 + x) / (1 - x) := by
  sorry

end OMA.S_mse_1954425
