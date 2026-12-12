import Mathlib

/-!
# 2d² = n² implies n is even

The question asks to show that `2 d² = n²` implies `n` is a multiple of `2`.
Formalized here for integers.

Source: https://math.stackexchange.com/questions/482030
-/

namespace OMA.S_mse_482030

theorem main : ∀ d n : ℤ, 2 * d ^ 2 = n ^ 2 → 2 ∣ n := by
  sorry

end OMA.S_mse_482030
