import Mathlib

/-!
# gcd(3k + 2, 5k + 3) = 1

The question asks to show that `gcd(3k + 2, 5k + 3) = 1` for an integer `k`.

Source: https://math.stackexchange.com/questions/1987689
-/

namespace OMA.S_mse_1987689

theorem main : ∀ k : ℤ, Int.gcd (3 * k + 2) (5 * k + 3) = 1 := by
  sorry

end OMA.S_mse_1987689
