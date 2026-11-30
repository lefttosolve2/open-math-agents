import Mathlib

/-!
# Injectivity of the cubic embedding map on the closed disk

Maher Boudabra, *Beyond Area: Perimeter Optimization in the Planar Skorokhod
Embedding Problem*, the original-domain injectivity assertion in the proof of
Theorem 4.4, for the cubic family in equation (4.4).
https://arxiv.org/abs/2611.23461

The polynomial z ↦ z + (b / 3) z³ is injective on the closed complex unit disk
for the full parameter range 0 < b ≤ 1. This includes the endpoint b = 1,
where its derivative vanishes at two boundary points.
-/

namespace OMA.S_arxiv_2611_23461

noncomputable def cubic (b : ℝ) (z : ℂ) : ℂ :=
  z + ((b : ℂ) / 3) * z ^ 3

theorem main : ∀ b : ℝ, 0 < b → b ≤ 1 →
    Set.InjOn (cubic b) (Metric.closedBall (0 : ℂ) 1) := by
  sorry

end OMA.S_arxiv_2611_23461
