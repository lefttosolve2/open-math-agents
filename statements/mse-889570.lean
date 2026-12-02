import Mathlib

/-!
# cot θ sec θ = 1 / sin θ

The question asks for a proof of `cot θ · sec θ = 1 / sin θ`.
Formalized here: for real `θ` with `sin θ ≠ 0` and `cos θ ≠ 0`, `cos θ / sin θ * (1 / cos θ) = 1 / sin θ`.

Source: https://math.stackexchange.com/questions/889570
-/

namespace OMA.S_mse_889570

theorem main : ∀ θ : ℝ, Real.sin θ ≠ 0 → Real.cos θ ≠ 0 → Real.cos θ / Real.sin θ * (1 / Real.cos θ) = 1 / Real.sin θ := by
  sorry

end OMA.S_mse_889570
