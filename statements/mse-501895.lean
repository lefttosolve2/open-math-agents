import Mathlib

/-!
# 12 divides n² - 1 when gcd(n, 6) = 1

The question asks for a proof that `12 ∣ n² - 1` if `gcd(n, 6) = 1`.
Formalized here: for an integer `n` with `gcd(n, 6) = 1`, `12 ∣ n ^ 2 - 1`.

Source: https://math.stackexchange.com/questions/501895
-/

namespace OMA.S_mse_501895

theorem main : ∀ n : ℤ, Int.gcd n 6 = 1 → (12 : ℤ) ∣ n ^ 2 - 1 := by
  sorry

end OMA.S_mse_501895
