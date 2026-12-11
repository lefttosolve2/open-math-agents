import Mathlib

/-!
# ‖x + ty‖ ≥ ‖x‖ for all t implies x · y = 0

The question: let `x, y ∈ ℝⁿ` with `‖x + ty‖ ≥ ‖x‖` for all real `t`; show `x · y = 0`. Squaring gives `2t⟨x, y⟩ + t²‖y‖² ≥ 0` for all `t`; taking `t = −⟨x, y⟩/(‖y‖² + 1)` gives `−⟨x, y⟩²(‖y‖² + 2)/(‖y‖² + 1)² ≥ 0`, so `⟨x, y⟩ = 0`.

Source: https://math.stackexchange.com/questions/2694178
-/

namespace OMA.S_mse_2694178

theorem main : ∀ (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)), (∀ t : ℝ, ‖x + t • y‖ ≥ ‖x‖) → inner ℝ x y = 0 := by
  sorry

end OMA.S_mse_2694178
