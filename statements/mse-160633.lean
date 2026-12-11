import Mathlib

/-!
# arctan((x + 1)/(1 − x)) = π/4 + arctan x for x < 1

The question: prove that `tan⁻¹((x + 1)/(1 − x)) = π/4 + tan⁻¹(x)`. As stated it holds exactly for `x < 1` (for `x > 1` the left side differs by `π`), so it is formalized with that hypothesis.

Source: https://math.stackexchange.com/questions/160633
-/

namespace OMA.S_mse_160633

theorem main : ∀ x : ℝ, x < 1 → Real.arctan ((x + 1) / (1 - x)) = Real.pi / 4 + Real.arctan x := by
  sorry

end OMA.S_mse_160633
