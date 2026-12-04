import Mathlib

/-!
# gcd(n^2 + 20, (n + 1)^2 + 20) divides 81

The question asks to show that for every natural number `n`, the greatest common divisor of `n^2 + 20` and `(n + 1)^2 + 20` divides `81`.

Source: https://math.stackexchange.com/questions/2314727
-/

namespace OMA.S_mse_2314727

theorem main : ∀ n : ℕ, Nat.gcd (n ^ 2 + 20) ((n + 1) ^ 2 + 20) ∣ 81 := by
  sorry

end OMA.S_mse_2314727
