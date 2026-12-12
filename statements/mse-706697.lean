import Mathlib

/-!
# (x^2 + 1) / (x^2 (1 - x)) > 8 on (0, 1)

The question asks to show `(x^2 + 1) / (x^2 (1 - x)) > 8` for `x ∈ (0, 1)`.
Formalized for real `x` with `0 < x < 1`.

Source: https://math.stackexchange.com/questions/706697
-/

namespace OMA.S_mse_706697

theorem main : ∀ x : ℝ, 0 < x → x < 1 → 8 < (x ^ 2 + 1) / (x ^ 2 * (1 - x)) := by
  sorry

end OMA.S_mse_706697
