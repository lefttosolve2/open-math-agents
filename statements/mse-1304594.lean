import Mathlib

/-!
# sin θ + cos θ ≥ 1 for an acute angle θ

The question asks for a proof that `sin θ + cos θ ≥ 1` for an acute angle `θ`.
Formalized here: for real `θ` with `0 < θ < π/2`, `1 ≤ sin θ + cos θ`.

Source: https://math.stackexchange.com/questions/1304594
-/

namespace OMA.S_mse_1304594

theorem main : ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 → 1 ≤ Real.sin θ + Real.cos θ := by
  sorry

end OMA.S_mse_1304594
