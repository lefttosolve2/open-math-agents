import Mathlib

/-!
# gcd(n, n+1) = 1

For every integer `n`, `gcd(n, n + 1) = 1`.

Source: https://math.stackexchange.com/questions/1646511
-/

namespace OMA.S_mse_1646511

theorem main : ∀ n : ℤ, Int.gcd n (n + 1) = 1 := by
  sorry

end OMA.S_mse_1646511
