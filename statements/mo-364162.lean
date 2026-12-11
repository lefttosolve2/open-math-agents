import Mathlib

/-!
# Best continuous approximation with uniformly convex values

Source <https://mathoverflow.net/questions/364162>

Use a paracompact Hausdorff domain and a real uniformly convex Banach target.
The local oscillation is expressed as a radius. For each point, take the
infimum over open neighborhoods of the Chebyshev radius of the image of the
neighborhood. In a real-valued target that radius is half the diameter. The
assertion asks for a bounded continuous map attaining the supremum of these
local radii as its uniform error.

For finite-dimensional targets this agrees with the local cluster-set radius
in the author’s complex-valued example.

Extended distances make the neighborhood infima and uniform suprema
well-defined. Boundedness of the original map and of the approximants makes
their uniform errors finite.
-/

namespace OMA.S_mo_364162

open scoped ENNReal

noncomputable def localRadius {X E : Type*} [TopologicalSpace X] [EMetricSpace E]
    (f : X → E) (x : X) : ℝ≥0∞ :=
  ⨅ (U : Set X) (_ : IsOpen U) (_ : x ∈ U),
    ⨅ center : E, ⨆ y : U, edist (f y) center

noncomputable def uniformError {X E : Type*} [EMetricSpace E] (f g : X → E) : ℝ≥0∞ :=
  ⨆ x, edist (f x) (g x)

theorem main :
    ∀ (X E : Type*) [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [UniformConvexSpace E]
      (f : X → E), Bornology.IsBounded (Set.range f) →
      ∃ g : BoundedContinuousFunction X E,
        uniformError f g = (⨆ x, localRadius f x) ∧
          ∀ h : BoundedContinuousFunction X E, uniformError f g ≤ uniformError f h := by sorry

end OMA.S_mo_364162
