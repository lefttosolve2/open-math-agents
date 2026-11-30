import Mathlib

/-!
# Convexity and Lipschitz continuity of distance to a convex set

Sigurd Angenent, Panagiota Daskalopoulos, and Natasa Sesum,
*Dynamics of Convex Mean Curvature Flow*, Proposition 3.2.
https://arxiv.org/abs/2305.17272

In Euclidean space the distance to a nonempty closed convex set is a convex
function with Lipschitz constant at most one. Nonemptiness is implicit in the
paper's definition of this distance as a minimum.
-/

namespace OMA.S_arxiv_2305_17272

theorem main :
    ∀ (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (hC : IsClosed C) (hne : C.Nonempty) (hconv : Convex ℝ C),
    ConvexOn ℝ Set.univ (fun x => Metric.infDist x C) ∧
      LipschitzWith 1 (fun x => Metric.infDist x C) := by
  sorry

end OMA.S_arxiv_2305_17272
