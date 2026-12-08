import Mathlib

/-!
# Weak-star and compact-convergence topologies agree on positive Radon measures
Source: https://mathoverflow.net/questions/352704
Let `X` be a locally compact Hausdorff space, `C_0(X)` the Banach space of real continuous functions
vanishing at infinity and `M(X) = C_0(X)'` its dual (the Radon measures, by Riesz-Markov).  The
positive cone `M⁺(X)` consists of the functionals that are nonnegative on nonnegative functions.
The claim answers the asker's question in the affirmative: on `M⁺(X)` the weak-star topology
coincides with the topology of uniform convergence on norm-compact subsets of `C_0(X)`.
-/

universe u

namespace OMA.S_mo_352704

/-- The positive elements of the dual of `C_0(X)` (the positive finite Radon measures). -/
def PosMeas (X : Type u) [TopologicalSpace X] : Set (StrongDual ℝ (ZeroAtInftyContinuousMap X ℝ)) :=
  {μ | ∀ f : ZeroAtInftyContinuousMap X ℝ, (∀ x, 0 ≤ f x) → 0 ≤ μ f}

theorem main : ∀ (X : Type u) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X],
    TopologicalSpace.induced
      (fun μ : PosMeas X => (StrongDual.toWeakDual μ.1 : WeakDual ℝ (ZeroAtInftyContinuousMap X ℝ)))
      inferInstance =
    TopologicalSpace.induced
      (fun μ : PosMeas X => ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ) ℝ
        {S : Set (ZeroAtInftyContinuousMap X ℝ) | IsCompact S} μ.1)
      inferInstance := by
  sorry

end OMA.S_mo_352704
