import Mathlib

/-!
# n² − n + 1 and n² + n − 1 are coprime for every integer n

The question: prove that `n² − n + 1` and `n² + n − 1` are relatively prime for any integer `n`. A common divisor divides the difference `2(n − 1)`; `n² − n + 1` is odd and `n(n − 1) + 1` is coprime to `n − 1`.

Source: https://math.stackexchange.com/questions/3874461
-/

namespace OMA.S_mse_3874461

theorem main : ∀ n : ℤ, Int.gcd (n ^ 2 - n + 1) (n ^ 2 + n - 1) = 1 := by
  sorry

end OMA.S_mse_3874461
