import Mathlib

/-!
# A continuous g : ℝ → ℝ vanishing on ℚ vanishes everywhere

The question: suppose `g : ℝ → ℝ` is continuous and `g(x) = 0` for rational `x`; prove `g(x) = 0` for all real `x`. `g` and the zero function are continuous and agree on the dense set `ℚ`, so they are equal.

Source: https://math.stackexchange.com/questions/1488655
-/

namespace OMA.S_mse_1488655

theorem main : ∀ g : ℝ → ℝ, Continuous g → (∀ q : ℚ, g q = 0) → ∀ x : ℝ, g x = 0 := by
  sorry

end OMA.S_mse_1488655
