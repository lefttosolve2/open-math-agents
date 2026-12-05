import Mathlib

/-!
# If −1 ≤ a ≤ 1 and −1 < b < 1 then −1 − ab ≤ a + b ≤ 1 + ab

The question asks: given that `−1 ≤ a ≤ 1` and `−1 < b < 1`, show that `−1 − ab ≤ a + b ≤ 1 + ab`.
Formalized here for real `a`, `b`.

Source: https://math.stackexchange.com/questions/1463310
-/

namespace OMA.S_mse_1463310

theorem main : ∀ a b : ℝ, -1 ≤ a → a ≤ 1 → -1 < b → b < 1 → -1 - a * b ≤ a + b ∧ a + b ≤ 1 + a * b := by
  sorry

end OMA.S_mse_1463310
