import Mathlib

/-!
# Atiyah's paper on complex structures on `S^6`

Source: https://mathoverflow.net/questions/253577
Credit: @PetrouilFan

The source asks about Atiyah's preprint (arXiv:1610.09366) claiming that the 6-sphere has
no complex structure, via `KR`-theory. The underlying mathematical question - does `S^6`
admit a complex structure? - is open. This file states the paper's claim: `S^6`, with its
usual topology, carries no structure of a complex manifold of complex dimension 3.
A proof or a refutation both settle the subject of the source.

A complex structure is a `ChartedSpace` over `ℂ^3` whose transition maps are complex
differentiable, i.e. `IsManifold` over the model `𝓘(ℂ, Fin 3 → ℂ)` at regularity 1
(over `ℂ`, `C^1` already means holomorphic).
-/

namespace OMA.S_mo_253577

open scoped Manifold Topology

theorem main :
    ¬ ∃ (c : ChartedSpace (Fin 3 → ℂ) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1)),
      letI := c
      IsManifold (𝓘(ℂ, Fin 3 → ℂ)) 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) := by
  sorry

end OMA.S_mo_253577
