import Mathlib

/-!
# A subspace of a separable metric space is separable

The question asks to show that a subset `Y` of a separable metric space `(X, d)` is separable.
Formalized here: the subtype `Y` is a separable space.

Source: https://math.stackexchange.com/questions/1628253
-/

namespace OMA.S_mse_1628253

theorem main : ∀ (X : Type) [MetricSpace X] [TopologicalSpace.SeparableSpace X] (Y : Set X), TopologicalSpace.SeparableSpace Y := by
  sorry

end OMA.S_mse_1628253
