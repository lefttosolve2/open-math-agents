import Mathlib

/-!
# The pointwise product of two continuous maps into a topological group is continuous

The question asks whether the product `f·g` of continuous maps `f, g` into a topological group is continuous.
Formalized here: for continuous `f g : X → G`, the map `x ↦ f x * g x` is continuous.

Source: https://math.stackexchange.com/questions/4589017
-/

namespace OMA.S_mse_4589017

theorem main : ∀ (X G : Type) [TopologicalSpace X] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (f g : X → G), Continuous f → Continuous g → Continuous (fun x => f x * g x) := by
  sorry

end OMA.S_mse_4589017
