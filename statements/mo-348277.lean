import Mathlib

/-!
# Schauder bases and the approximation property in locally convex spaces

This states the general approximation-property question for Hausdorff locally
convex spaces over the real or complex numbers.
[MathOverflow question 348277](https://mathoverflow.net/questions/348277)

Local convexity uses the underlying real scalar action. The Schauder basis has
continuous linear coordinate functionals, biorthogonality, and convergence of
the initial partial sums in their natural order. The finite-basis case already
has the approximation property because its identity has finite rank.
The conclusion uses the topology of uniform convergence on compact subsets,
expressed by one zero-neighborhood for the error at every point of the compact set.
-/

namespace OMA.S_mo_348277

open Filter
open scoped BigOperators Topology

universe u v

/-- A countable Schauder basis for the specified topological vector space. -/
def HasSchauderBasis (𝕜 : Type u) (E : Type v)
    [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] : Prop :=
  ∃ (basis : ℕ → E) (coord : ℕ → E →L[𝕜] 𝕜),
    (∀ i j, coord i (basis j) = if i = j then 1 else 0) ∧
    ∀ x : E, Tendsto (fun n => ∑ i ∈ Finset.range n, coord i x • basis i) atTop (𝓝 x)

theorem main : ∀ (𝕜 : Type u) [RCLike 𝕜] (E : Type v)
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E],
    HasSchauderBasis 𝕜 E → ∀ (K U : Set E), IsCompact K → U ∈ 𝓝 (0 : E) →
      ∃ T : E →L[𝕜] E, Module.Finite 𝕜 T.toLinearMap.range ∧
        ∀ x ∈ K, T x - x ∈ U := by
  sorry

end OMA.S_mo_348277
