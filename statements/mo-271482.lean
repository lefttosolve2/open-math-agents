import Mathlib

/-!
# Hausdorff dimension and sigma finiteness

Source: https://mathoverflow.net/questions/271482
Credit: @mikaeldusenne

The existence question in the post and its author's clarification.
The Holder constant may depend on the exponent. The graph carries the
Euclidean metric, and sigma finiteness refers to one-dimensional Hausdorff
measure restricted to the graph.

We use global Holder estimates. For this existence question, local estimates
and an additional boundedness requirement give equivalent formulations:
some compact interval must retain a non-sigma-finite graph, and restricting
to that interval then extending constantly at both ends gives a bounded
function with global Holder estimates of every exponent in (0, 1).
-/

namespace OMA.S_mo_271482

open scoped NNReal

/-- The graph of a real function in the Euclidean plane. -/
def graph (f : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 1 = f (p 0)}

theorem main : ∃ f : ℝ → ℝ,
    (∀ α : ℝ≥0, 0 < α → α < 1 → ∃ C : ℝ≥0, HolderWith C α f) ∧
    ¬ MeasureTheory.SigmaFinite
      ((MeasureTheory.Measure.hausdorffMeasure 1).restrict (graph f)) := by
  sorry

end OMA.S_mo_271482
