import Mathlib

/-!
# The integers n with (2n − 1) ∣ 16(n² − n − 1)² are −12, −2, 0, 1, 3, 13

The question asks for all integers `n` such that `16(n² − n − 1)²/(2n − 1)` is an integer. Since `16(n² − n − 1)² ≡ 25 (mod 2n − 1)`, these are exactly `n ∈ {−12, −2, 0, 1, 3, 13}`.
Formalized here as a divisibility statement over ℤ.

Source: https://math.stackexchange.com/questions/3536371
-/

namespace OMA.S_mse_3536371

theorem main : ∀ n : ℤ, (2 * n - 1) ∣ 16 * (n ^ 2 - n - 1) ^ 2 ↔ n = -12 ∨ n = -2 ∨ n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 13 := by
  sorry

end OMA.S_mse_3536371
