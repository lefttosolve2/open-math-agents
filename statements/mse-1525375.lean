import Mathlib

/-!
# If (k, l) = 1 and a₁b₂ − a₂b₁ = 1 then (b₂k − b₁l, a₁l − a₂k) = 1

The question asks: if `(k, l) = 1`, show that `(b₂k − b₁l, a₁l − a₂k) = 1` given `a₁b₂ − a₂b₁ = 1`.
Formalized here for integers, with `(·, ·)` the gcd.

Source: https://math.stackexchange.com/questions/1525375
-/

namespace OMA.S_mse_1525375

theorem main : ∀ a₁ a₂ b₁ b₂ k l : ℤ, Int.gcd k l = 1 → a₁ * b₂ - a₂ * b₁ = 1 → Int.gcd (b₂ * k - b₁ * l) (a₁ * l - a₂ * k) = 1 := by
  sorry

end OMA.S_mse_1525375
