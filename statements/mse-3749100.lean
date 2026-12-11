import Mathlib

/-!
# 3115ₓ + 4514ₓ = 10632ₓ holds exactly in base 7

The question asks for the base `x` in which `3115ₓ + 4514ₓ = 10632ₓ`; the answer is `x = 7`.
Formalized here with the numerals expanded in base `x`, for bases `x ≥ 7` (the digit `6` must be a valid digit): the equation holds iff `x = 7`.

Source: https://math.stackexchange.com/questions/3749100
-/

namespace OMA.S_mse_3749100

theorem main : ∀ x : ℕ, 7 ≤ x → ((3 * x ^ 3 + x ^ 2 + x + 5) + (4 * x ^ 3 + 5 * x ^ 2 + x + 4) = x ^ 4 + 6 * x ^ 2 + 3 * x + 2 ↔ x = 7) := by
  sorry

end OMA.S_mse_3749100
