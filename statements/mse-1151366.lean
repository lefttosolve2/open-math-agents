import Mathlib

/-!
# If gcd(a,b) = 1, a | c and b | c then ab | c

The question asks for a proof that for integers `a, b, c`, if `gcd(a, b) = 1`, `a ∣ c` and `b ∣ c` then `a b ∣ c`.
Formalized here: `Int.gcd a b = 1 → a ∣ c → b ∣ c → a * b ∣ c`.

Source: https://math.stackexchange.com/questions/1151366
-/

namespace OMA.S_mse_1151366

theorem main : ∀ a b c : ℤ, Int.gcd a b = 1 → a ∣ c → b ∣ c → a * b ∣ c := by
  sorry

end OMA.S_mse_1151366
