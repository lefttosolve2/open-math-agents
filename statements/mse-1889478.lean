import Mathlib

/-!
# If tan a = 1/7 and sin b = 1/√10 with a, b ∈ (0, π/2), then a + 2b = π/4

The question: given `tan a = 1/7`, `sin b = 1/√10` and `a, b ∈ (0, π/2)`, show `a + 2b = π/4`. Then `cos b = 3/√10`, so `tan b = 1/3`; `a = arctan(1/7)`, `b = arctan(1/3)`, and the arctan addition formula gives `2 arctan(1/3) = arctan(3/4)` and `arctan(1/7) + arctan(3/4) = arctan 1 = π/4`.

Source: https://math.stackexchange.com/questions/1889478
-/

namespace OMA.S_mse_1889478

theorem main : ∀ a b : ℝ, a ∈ Set.Ioo 0 (Real.pi / 2) → b ∈ Set.Ioo 0 (Real.pi / 2) → Real.tan a = 1 / 7 → Real.sin b = 1 / Real.sqrt 10 → a + 2 * b = Real.pi / 4 := by
  sorry

end OMA.S_mse_1889478
