import Mathlib

/-!
# If a > 1, b ∣ a² + 1 and b > a then b − a > √a

The question asks: if `a > 1`, `b ∣ a² + 1` and `b > a`, prove that `b − a > √a`.
Formalized here for natural `a`, `b`.

Source: https://math.stackexchange.com/questions/2293476
-/

namespace OMA.S_mse_2293476

theorem main : ∀ a b : ℕ, 1 < a → b ∣ a ^ 2 + 1 → a < b → Real.sqrt a < (b : ℝ) - a := by
  sorry

end OMA.S_mse_2293476
