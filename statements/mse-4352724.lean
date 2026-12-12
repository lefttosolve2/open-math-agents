import Mathlib

/-!
# (b1 + b2)^2 ≤ (a1 + a2)(c1 + c2)

The question asks: if `a_k, b_k, c_k` are positive reals with `a_k c_k - b_k^2 ≥ 0` for `k = 1, 2`, show `(b_1 + b_2)^2 ≤ (a_1 + a_2)(c_1 + c_2)`.

Source: https://math.stackexchange.com/questions/4352724
-/

namespace OMA.S_mse_4352724

theorem main : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ, 0 < a₁ → 0 < a₂ → 0 < b₁ → 0 < b₂ → 0 < c₁ → 0 < c₂ → a₁ * c₁ - b₁ ^ 2 ≥ 0 → a₂ * c₂ - b₂ ^ 2 ≥ 0 → (b₁ + b₂) ^ 2 ≤ (a₁ + a₂) * (c₁ + c₂) := by
  sorry

end OMA.S_mse_4352724
