import Mathlib

/-!
# If a² = b² + c² then one of a, b, c is even and one is a multiple of 5

The question asks: if three positive integers satisfy `a² = b² + c²`, show that among them there is a multiple of `2` and a multiple of `5`.

Source: https://math.stackexchange.com/questions/2446502
-/

namespace OMA.S_mse_2446502

theorem main : ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c → a ^ 2 = b ^ 2 + c ^ 2 → ((2 : ℤ) ∣ a ∨ (2 : ℤ) ∣ b ∨ (2 : ℤ) ∣ c) ∧ ((5 : ℤ) ∣ a ∨ (5 : ℤ) ∣ b ∨ (5 : ℤ) ∣ c) := by
  sorry

end OMA.S_mse_2446502
