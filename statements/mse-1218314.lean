import Mathlib

/-!
# |x₁y₁ − x₂y₂| ≤ |x₁ − x₂| + |y₁ − y₂| on [0, 1]²

The question asks to prove that for `(x₁, y₁), (x₂, y₂) ∈ [0, 1]²`, `|x₁y₁ − x₂y₂| ≤ |x₁ − x₂| + |y₁ − y₂|`.

Source: https://math.stackexchange.com/questions/1218314
-/

namespace OMA.S_mse_1218314

theorem main : ∀ x₁ y₁ x₂ y₂ : ℝ, 0 ≤ x₁ → x₁ ≤ 1 → 0 ≤ y₁ → y₁ ≤ 1 → 0 ≤ x₂ → x₂ ≤ 1 → 0 ≤ y₂ → y₂ ≤ 1 → |x₁ * y₁ - x₂ * y₂| ≤ |x₁ - x₂| + |y₁ - y₂| := by
  sorry

end OMA.S_mse_1218314
