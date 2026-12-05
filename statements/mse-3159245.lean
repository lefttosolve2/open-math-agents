import Mathlib

/-!
# If gcd(m, 21) = 1 then 63 ∣ m⁶ − 1

The question asks to show that if an integer `m` has greatest common divisor `1` with `21`, then `m⁶ − 1` is divisible by `63`.

Source: https://math.stackexchange.com/questions/3159245
-/

namespace OMA.S_mse_3159245

theorem main : ∀ m : ℤ, Int.gcd m 21 = 1 → (63 : ℤ) ∣ m ^ 6 - 1 := by
  sorry

end OMA.S_mse_3159245
