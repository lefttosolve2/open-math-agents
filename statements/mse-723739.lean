import Mathlib

/-!
# If 7 ∣ a² + b² then 7 ∣ a and 7 ∣ b

The question asks to show that `7 ∣ a² + b²` implies `7 ∣ a` and `7 ∣ b`.
Formalized here for integers `a`, `b`.

Source: https://math.stackexchange.com/questions/723739
-/

namespace OMA.S_mse_723739

theorem main : ∀ a b : ℤ, (7 : ℤ) ∣ a ^ 2 + b ^ 2 → (7 : ℤ) ∣ a ∧ (7 : ℤ) ∣ b := by
  sorry

end OMA.S_mse_723739
