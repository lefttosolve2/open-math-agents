import Mathlib

/-!
# a + b + c = 0 makes 32(a⁴ + b⁴ + c⁴) a perfect square

The question asks for a proof that `a + b + c = 0` implies `32(a⁴ + b⁴ + c⁴)` is a perfect square.
Formalized here: for integers `a, b, c` with `a + b + c = 0`, `32 * (a ^ 4 + b ^ 4 + c ^ 4)` is a square.

Source: https://math.stackexchange.com/questions/2161515
-/

namespace OMA.S_mse_2161515

theorem main : ∀ a b c : ℤ, a + b + c = 0 → IsSquare (32 * (a ^ 4 + b ^ 4 + c ^ 4)) := by
  sorry

end OMA.S_mse_2161515
