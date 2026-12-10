import Mathlib

namespace OMA.S_mo_194442

/-- Krein–Milman Theorem: every compact convex subset of a Hausdorff locally convex real
topological vector space is the closed convex hull of its extreme points. -/
theorem main :
    ∀ {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
      [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
      {s : Set E}, IsCompact s → Convex ℝ s →
      closure (convexHull ℝ (Set.extremePoints ℝ s)) = s := by
  sorry

end OMA.S_mo_194442
