import Mathlib

/-!
# gcd(a + b, lcm(a, b)) = gcd(a, b)

The question asks: let `a, b ∈ ℕ*`; prove that `gcd(a + b, lcm(a, b)) = gcd(a, b)`.

Source: https://math.stackexchange.com/questions/1854540
-/

namespace OMA.S_mse_1854540

theorem main : ∀ a b : ℕ, 0 < a → 0 < b → Nat.gcd (a + b) (Nat.lcm a b) = Nat.gcd a b := by
  sorry

end OMA.S_mse_1854540
