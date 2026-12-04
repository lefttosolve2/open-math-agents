import Mathlib

/-!
# If a | c and b | c then ab | c gcd(a, b)

The question asks: for non-zero integers `a, b`, an integer `c` and `d = gcd(a, b)`, prove that if `a ∣ c` and `b ∣ c` then `ab ∣ cd`.
Formalized here over `ℤ` with `d = Int.gcd a b` (cast to `ℤ`).

Source: https://math.stackexchange.com/questions/785465
-/

namespace OMA.S_mse_785465

theorem main : ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → a ∣ c → b ∣ c → a * b ∣ c * (Int.gcd a b : ℤ) := by
  sorry

end OMA.S_mse_785465
