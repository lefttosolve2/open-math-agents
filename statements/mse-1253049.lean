import Mathlib

/-!
# A map from ℝ to a discrete space is continuous iff it is constant

The question: show that a function from `ℝ` with the standard metric to `ℝ` with the discrete metric is continuous if and only if it is constant. Stated for any target `Y` with the discrete topology (the discrete metric induces it). `ℝ` is connected, so a continuous map into a discrete space is constant; a constant map is continuous.

Source: https://math.stackexchange.com/questions/1253049
-/

namespace OMA.S_mse_1253049

theorem main : ∀ (Y : Type) [TopologicalSpace Y] [DiscreteTopology Y] (f : ℝ → Y), Continuous f ↔ ∃ c : Y, ∀ x, f x = c := by
  sorry

end OMA.S_mse_1253049
