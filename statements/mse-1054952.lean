import Mathlib

/-!
# gcd(6n - 1, 2n - 4) is 1 or 11

The question asks to prove that `gcd(6n − 1, 2n − 4) = 1` or `11`.
Formalized here for every integer `n`.

Source: https://math.stackexchange.com/questions/1054952
-/

namespace OMA.S_mse_1054952

theorem main : ∀ n : ℤ, Int.gcd (6 * n - 1) (2 * n - 4) = 1 ∨ Int.gcd (6 * n - 1) (2 * n - 4) = 11 := by
  sorry

end OMA.S_mse_1054952
