import Mathlib

/-!
# If gcd(a, c) = d and a ∣ bc then a ∣ bd

The question asks: let `a, b, c ∈ ℤ` with `gcd(a, c) = d`; prove that if `a ∣ bc` then `a ∣ bd`.

Source: https://math.stackexchange.com/questions/2856026
-/

namespace OMA.S_mse_2856026

theorem main : ∀ a b c : ℤ, ∀ d : ℕ, Int.gcd a c = d → a ∣ b * c → a ∣ b * d := by
  sorry

end OMA.S_mse_2856026
