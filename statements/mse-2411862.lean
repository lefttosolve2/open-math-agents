import Mathlib

/-!
# 5n^3 + 7n^5 ≡ 0 mod 12

The question asks to show that `5n³ + 7n⁵ ≡ 0 (mod 12)` for all integers `n`.
Formalized here: `12 ∣ 5 * n ^ 3 + 7 * n ^ 5` for every integer `n`.

Source: https://math.stackexchange.com/questions/2411862
-/

namespace OMA.S_mse_2411862

theorem main : ∀ n : ℤ, (12 : ℤ) ∣ 5 * n ^ 3 + 7 * n ^ 5 := by
  sorry

end OMA.S_mse_2411862
