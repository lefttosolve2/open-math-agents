import Mathlib

/-!
# (x−y)² + (y−z)² + (z−x)² = (2n+1)xyz ⟹ (2n+1)(x+y+z) + 6 ∣ x³ + y³ + z³

The question: let `n, x, y, z` be positive integers such that `(x − y)² + (y − z)² + (z − x)² = (2n + 1)xyz`. Prove that `(2n + 1)(x + y + z) + 6` divides `x³ + y³ + z³`.

Source: https://math.stackexchange.com/questions/2203156
-/

namespace OMA.S_mse_2203156

theorem main : ∀ n x y z : ℤ, 0 < n → 0 < x → 0 < y → 0 < z → (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = (2 * n + 1) * x * y * z → (2 * n + 1) * (x + y + z) + 6 ∣ x ^ 3 + y ^ 3 + z ^ 3 := by
  sorry

end OMA.S_mse_2203156
