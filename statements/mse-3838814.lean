import Mathlib

/-!
# gcd(n³ − n, 2n² − 1) = 1 for every integer n

The question asks for all possible values of `gcd(n³ − n, 2n² − 1)`. The gcd is always `1`.
Formalized here for every integer `n`.

Source: https://math.stackexchange.com/questions/3838814
-/

namespace OMA.S_mse_3838814

theorem main : ∀ n : ℤ, Int.gcd (n ^ 3 - n) (2 * n ^ 2 - 1) = 1 := by
  sorry

end OMA.S_mse_3838814
