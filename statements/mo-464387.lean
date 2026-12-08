import Mathlib

/-!
# Is a $C^1$ surface with $C^1$ boundary and uniformly continuous normal a manifold with boundary?

Source: https://mathoverflow.net/questions/464387
Credit: @bufoproover

Let `S` be an oriented embedded `C¹` surface without boundary in Euclidean
three-space. Suppose its closure, with the subspace topology, is a topological
surface modeled on the closed Euclidean half-plane, and that its manifold
boundary is an embedded `C¹` one-dimensional manifold without boundary.
The boundary here is the manifold boundary, not the ambient frontier.

The orientation is specified by a unit normal field, perpendicular to the
image of the differential of the inclusion at every point of `S`. If this
field is uniformly continuous for the induced Euclidean metric, so that it
extends continuously to the closure, must the closure admit a `C¹` manifold
structure with boundary for which its inclusion into Euclidean three-space
is a `C¹` embedding?

The affirmative implication below uses the hypotheses as posted. It does not
add the hypothesis of the variant in which `S` equals the topological
manifold interior of its closure.
-/

namespace OMA.S_mo_464387

open Set Manifold
open scoped Manifold InnerProductSpace

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def IsC1Curve (B : Set (E 3)) : Prop :=
  ∃ charts : ChartedSpace (E 1) B,
    letI := charts
    IsManifold (𝓡 1) 1 B ∧
      IsSmoothEmbedding (𝓡 1) (𝓡 3) 1 (Subtype.val : B → E 3)

theorem main :
    ∀ (S : Set (E 3)) (surfaceCharts : ChartedSpace (E 2) S)
      (closureCharts : ChartedSpace (EuclideanHalfSpace 2) (closure S))
      (N : S → E 3),
      letI := surfaceCharts
      letI := closureCharts
      IsManifold (𝓡 2) 1 S →
      IsSmoothEmbedding (𝓡 2) (𝓡 3) 1 (Subtype.val : S → E 3) →
      IsC1Curve
        ((Subtype.val : closure S → E 3) '' (𝓡∂ 2).boundary (closure S)) →
      (∀ x : S, ‖N x‖ = 1 ∧
        ∀ v : E 2,
          ⟪N x, mfderiv (𝓡 2) (𝓡 3) (Subtype.val : S → E 3) x v⟫_ℝ = 0) →
      UniformContinuous N →
      ∃ smoothCharts : ChartedSpace (EuclideanHalfSpace 2) (closure S),
        letI := smoothCharts
        IsManifold (𝓡∂ 2) 1 (closure S) ∧
          IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) 1 (Subtype.val : closure S → E 3) := by
  sorry

end OMA.S_mo_464387
