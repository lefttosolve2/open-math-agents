import Mathlib

/-!
# For odd a, (a^2 + 3)(a^2 + 7) is a multiple of 32

The question asks to prove that for every odd integer `a` there is an integer `b` with `(a^2 + 3)(a^2 + 7) = 32b`.

Source: https://math.stackexchange.com/questions/1593273
-/

namespace OMA.S_mse_1593273

theorem main : ∀ a : ℤ, Odd a → ∃ b : ℤ, (a ^ 2 + 3) * (a ^ 2 + 7) = 32 * b := by
  sorry

end OMA.S_mse_1593273
