import Mathlib

/-!
# If ad − bc divides a and c then gcd(an + b, cn + d) = 1

The question asks: for fixed positive integers `a, b, c, d` with `(ad − bc) ∣ a` and `(ad − bc) ∣ c`, show that `gcd(an + b, cn + d) = 1` for every `n ∈ ℕ`.
Formalized here with `a, b, c, d : ℤ` positive and `n : ℕ`.

Source: https://math.stackexchange.com/questions/3260068
-/

namespace OMA.S_mse_3260068

theorem main : ∀ a b c d : ℤ, 0 < a → 0 < b → 0 < c → 0 < d → (a * d - b * c) ∣ a → (a * d - b * c) ∣ c → ∀ n : ℕ, Int.gcd (a * n + b) (c * n + d) = 1 := by
  sorry

end OMA.S_mse_3260068
