import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Lipschitz approximation on compact sets in Banach spaces

MathOverflow question 196155
https://mathoverflow.net/questions/196155
Credit: @deepqntm
-/

namespace OMA.S_mo_196155

open scoped NNReal

private def HasApproximationProperty (𝕜 X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ (K : Set X), IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ T : X →L[𝕜] X, FiniteDimensional 𝕜 T.toLinearMap.range ∧
      ∀ x ∈ K, ‖T x - x‖ < ε

/-- Can finite-rank linear approximation on compact sets be characterized by
approximation with globally Lipschitz maps whose full images are relatively compact? -/
theorem main :
    ∀ (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [CompleteSpace X],
      HasApproximationProperty 𝕜 X ↔
        ∀ (K : Set X), IsCompact K → ∀ ε : ℝ, 0 < ε →
          ∃ (f : X → X) (C : ℝ≥0), LipschitzWith C f ∧
            IsCompact (closure (Set.range f)) ∧ ∀ x ∈ K, ‖f x - x‖ < ε := by
  sorry

end OMA.S_mo_196155
