import Mathlib

/-!
# Every finite metric space is discrete

The question asks for a proof that every finite metric space is discrete.
Formalized here: a metric space with finitely many points carries the discrete topology.

Source: https://math.stackexchange.com/questions/568517
-/

namespace OMA.S_mse_568517

theorem main : ∀ (X : Type) [MetricSpace X] [Finite X], DiscreteTopology X := by
  sorry

end OMA.S_mse_568517
