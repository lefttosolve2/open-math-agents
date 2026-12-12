import Mathlib

/-!
# gcd(a, bc) divides gcd(a, b) gcd(a, c)

The question asks whether `gcd(a, bc)` divides `gcd(a, b)·gcd(a, c)`.
Formalized here: for natural numbers `a b c`, `Nat.gcd a (b * c) ∣ Nat.gcd a b * Nat.gcd a c`.

Source: https://math.stackexchange.com/questions/1492022
-/

namespace OMA.S_mse_1492022

theorem main : ∀ a b c : ℕ, Nat.gcd a (b * c) ∣ Nat.gcd a b * Nat.gcd a c := by
  sorry

end OMA.S_mse_1492022
