import Mathlib

/-!
# If a1 b2 - a2 b1 = ±1 then gcd(a1 + a2, b1 + b2) = 1

The question asks to show that if `a₁b₂ − a₂b₁ = ±1`, then `gcd(a₁ + a₂, b₁ + b₂) = 1`.
Formalized here for integers.

Source: https://math.stackexchange.com/questions/2462741
-/

namespace OMA.S_mse_2462741

theorem main : ∀ a₁ a₂ b₁ b₂ : ℤ, (a₁ * b₂ - a₂ * b₁ = 1 ∨ a₁ * b₂ - a₂ * b₁ = -1) → Int.gcd (a₁ + a₂) (b₁ + b₂) = 1 := by
  sorry

end OMA.S_mse_2462741
