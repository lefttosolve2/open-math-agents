import Mathlib

/-!
# (x² - 4)/(x - 2) = x + 2 for x ≠ 2

The question asks whether `(x² − 4)/(x − 2)` is the same function as `x + 2`.
Formalized here: for real `x ≠ 2`, `(x² − 4)/(x − 2) = x + 2`.

Source: https://math.stackexchange.com/questions/454849
-/

namespace OMA.S_mse_454849

theorem main : ∀ x : ℝ, x ≠ 2 → (x ^ 2 - 4) / (x - 2) = x + 2 := by
  sorry

end OMA.S_mse_454849
