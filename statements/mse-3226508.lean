import Mathlib

/-!
# A continuous f with f(x) = f(eᵗx) for all t ≥ 0 is constant

The question (ISI BStat/BMath entrance 2018): `f : ℝ → ℝ` is continuous and `f(x) = f(eᵗx)` for all `x ∈ ℝ` and `t ≥ 0`; show `f` is constant. For `0 < s < 1`, `y = e^{−ln s}(sy)` with `−ln s > 0`, so `f(sy) = f(y)`; letting `s → 0⁺` and using continuity, `f(y) = f(0)` for every `y`.

Source: https://math.stackexchange.com/questions/3226508
-/

namespace OMA.S_mse_3226508

theorem main : ∀ f : ℝ → ℝ, Continuous f → (∀ x t : ℝ, 0 ≤ t → f x = f (Real.exp t * x)) → ∀ x y : ℝ, f x = f y := by
  sorry

end OMA.S_mse_3226508
