import Mathlib

/-!
# If a + b <= 1/2 then ((1-a)/a)((1-b)/b) >= 1

The question asks to prove or disprove: for positive `a, b` with `a + b ≤ 1/2`, `((1-a)/a)((1-b)/b) ≥ 1`.
Formalized here (it is true) for real `a, b > 0`.

Source: https://math.stackexchange.com/questions/3245841
-/

namespace OMA.S_mse_3245841

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → a + b ≤ 1 / 2 → 1 ≤ (1 - a) / a * ((1 - b) / b) := by
  sorry

end OMA.S_mse_3245841
