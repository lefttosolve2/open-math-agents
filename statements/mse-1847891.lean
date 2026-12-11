import Mathlib

/-!
# ∫₀ˣ e^{−t²} dt > x e^{−x²} for x > 0

The question: show `∫₀ˣ e^{−t²} dt > x e^{−x²}` for all `x > 0`. On `[0, x]`, `e^{−t²} ≥ e^{−x²}` with strict inequality at `t = 0`, and both sides are continuous, so the integrals compare strictly; `∫₀ˣ e^{−x²} dt = x e^{−x²}`.

Source: https://math.stackexchange.com/questions/1847891
-/

namespace OMA.S_mse_1847891

theorem main : ∀ x : ℝ, 0 < x → x * Real.exp (-x ^ 2) < ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) := by
  sorry

end OMA.S_mse_1847891
