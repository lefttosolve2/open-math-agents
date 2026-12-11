import Mathlib

/-!
# If lcm(a, b) = 16 gcd(a, b) then a | b or b | a

The question asks whether, for natural numbers `a, b` with `lcm(a, b) = 16 · gcd(a, b)`, it always holds that `a ∣ b` or `b ∣ a`. It does.
Formalized for positive `a, b`.

Source: https://math.stackexchange.com/questions/3471684
-/

namespace OMA.S_mse_3471684

theorem main : ∀ a b : ℕ, 0 < a → 0 < b → Nat.lcm a b = 16 * Nat.gcd a b → a ∣ b ∨ b ∣ a := by
  sorry

end OMA.S_mse_3471684
