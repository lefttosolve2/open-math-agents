import Mathlib

/-!
# An integer root of x² + ax + b = 0 divides b

The question asks: if `x² + ax + b = 0` has an integer solution, show that it divides `b`.
Formalized here for integer coefficients `a`, `b`.

Source: https://math.stackexchange.com/questions/2754333
-/

namespace OMA.S_mse_2754333

theorem main : ∀ a b x : ℤ, x ^ 2 + a * x + b = 0 → x ∣ b := by
  sorry

end OMA.S_mse_2754333
