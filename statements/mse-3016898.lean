import Mathlib

/-!
# gcd(3n - 4, n^2 + 1) = 1 exactly when n ≢ 3 (mod 5)

The question asks for all `n ∈ ℤ` such that `3n - 4` and `n^2 + 1` are coprime. The answer: exactly those `n` with `n ≢ 3 (mod 5)`; any common divisor divides `9(n^2 + 1) - (3n + 4)(3n - 4) = 25`.

Source: https://math.stackexchange.com/questions/3016898
-/

namespace OMA.S_mse_3016898

theorem main : ∀ n : ℤ, Int.gcd (3 * n - 4) (n ^ 2 + 1) = 1 ↔ n % 5 ≠ 3 := by
  sorry

end OMA.S_mse_3016898
