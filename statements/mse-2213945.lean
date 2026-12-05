import Mathlib

/-!
# φ(a)φ(b) = φ(gcd(a, b)) φ(lcm(a, b))

The question asks to prove `φ(a)φ(b) = φ(gcd(a, b)) φ(lcm(a, b))` for Euler's totient `φ`. Formalized for all natural numbers `a, b` (for `a = b = 0` both sides are `0`).

Source: https://math.stackexchange.com/questions/2213945
-/

namespace OMA.S_mse_2213945

theorem main : ∀ a b : ℕ, Nat.totient a * Nat.totient b = Nat.totient (Nat.gcd a b) * Nat.totient (Nat.lcm a b) := by
  sorry

end OMA.S_mse_2213945
