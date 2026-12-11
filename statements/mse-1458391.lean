import Mathlib

/-!
# x^2 divides (x+1)^n - n x - 1

The question asks for an induction proof that `(x+1)^n - n x - 1` is divisible by `x^2`. Formalized here
for every natural number `n` and integer `x`.

Source: https://math.stackexchange.com/questions/1458391
-/

namespace OMA.S_mse_1458391

theorem main : ∀ (n : ℕ) (x : ℤ), x ^ 2 ∣ (x + 1) ^ n - n * x - 1 := by
  sorry

end OMA.S_mse_1458391
