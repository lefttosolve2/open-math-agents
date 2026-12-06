import Mathlib

/-!
# If 42ⁿ − 1 is prime then n is odd

The question: prove that if `42ⁿ − 1` is prime then `n` is odd. Stated for natural `n`. `41 = 42 − 1` divides `42ⁿ − 1`, so a prime `42ⁿ − 1` equals `41`, which forces `n = 1`.

Source: https://math.stackexchange.com/questions/1456401
-/

namespace OMA.S_mse_1456401

theorem main : ∀ n : ℕ, (42 ^ n - 1).Prime → Odd n := by
  sorry

end OMA.S_mse_1456401
