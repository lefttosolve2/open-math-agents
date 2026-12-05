import Mathlib

/-!
# If gcd(m,15) = gcd(n,15) = 1 then 15 ∣ m⁴ + n⁴ or 15 ∣ m⁴ − n⁴

The question asks to show that if `gcd(m, 15) = gcd(n, 15) = 1` then `15 ∣ m⁴ + n⁴` or `15 ∣ m⁴ − n⁴`.
Formalized here for integers `m`, `n`.

Source: https://math.stackexchange.com/questions/2706517
-/

namespace OMA.S_mse_2706517

theorem main : ∀ m n : ℤ, Int.gcd m 15 = 1 → Int.gcd n 15 = 1 → (15 : ℤ) ∣ m ^ 4 + n ^ 4 ∨ (15 : ℤ) ∣ m ^ 4 - n ^ 4 := by
  sorry

end OMA.S_mse_2706517
