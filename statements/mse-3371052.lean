import Mathlib

/-!
# If n ≥ 3 and n^2 + 1 is prime, n ends in 0, 4 or 6

The question asks to prove that if `n ≥ 3` and `n^2 + 1` is prime, then the last digit of `n` is `0, 4` or `6`. Formalized for natural `n`.

Source: https://math.stackexchange.com/questions/3371052
-/

namespace OMA.S_mse_3371052

theorem main : ∀ n : ℕ, 3 ≤ n → (n ^ 2 + 1).Prime → n % 10 = 0 ∨ n % 10 = 4 ∨ n % 10 = 6 := by
  sorry

end OMA.S_mse_3371052
