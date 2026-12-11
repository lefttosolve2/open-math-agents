import Mathlib

/-!
# gcd(a, b) = 1 iff gcd(a + b, ab) = 1

The question asks to prove `gcd(a,b) = 1 ⟺ gcd(a+b, ab) = 1`.
Formalized here for natural `a, b`.

Source: https://math.stackexchange.com/questions/2909238
-/

namespace OMA.S_mse_2909238

theorem main : ∀ a b : ℕ, Nat.gcd a b = 1 ↔ Nat.gcd (a + b) (a * b) = 1 := by
  sorry

end OMA.S_mse_2909238
