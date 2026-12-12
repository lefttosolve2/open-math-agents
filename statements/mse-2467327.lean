import Mathlib

/-!
# If 21 ∣ a² + b² then 441 ∣ a² + b²

The question asks to prove that `441 ∣ a² + b²` whenever `21 ∣ a² + b²`.
Formalized here for integers `a`, `b`.

Source: https://math.stackexchange.com/questions/2467327
-/

namespace OMA.S_mse_2467327

theorem main : ∀ a b : ℤ, (21 : ℤ) ∣ a ^ 2 + b ^ 2 → (441 : ℤ) ∣ a ^ 2 + b ^ 2 := by
  sorry

end OMA.S_mse_2467327
