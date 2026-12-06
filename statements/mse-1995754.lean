import Mathlib

/-!
# If gcd(a, b) = 1, then gcd(a + b, a² + b²) is 1 or 2

The question: assuming `gcd(a, b) = 1`, show `gcd(a + b, a² + b²) = 1` or `2`. Formalized for natural numbers. With `d` the gcd: `d ∣ (a+b)² − (a²+b²) = 2ab`, then `d ∣ 2a(a+b) − 2ab = 2a²` and likewise `d ∣ 2b²`, so `d ∣ gcd(2a², 2b²) = 2`.

Source: https://math.stackexchange.com/questions/1995754
-/

namespace OMA.S_mse_1995754

theorem main : ∀ a b : ℕ, Nat.Coprime a b → Nat.gcd (a + b) (a ^ 2 + b ^ 2) = 1 ∨ Nat.gcd (a + b) (a ^ 2 + b ^ 2) = 2 := by
  sorry

end OMA.S_mse_1995754
