import Mathlib

/-!
# Does support on the Fourier sphere suffice for the eigenvalue equation?

Eigenfunctions of the Laplacian on Euclidean space in Fourier space.
https://mathoverflow.net/questions/483823

The statement is the proposed converse from the question, at unit radius.
The answer identifies the radial derivative of a delta on the sphere as a
counterexample: the support is on the sphere but the multiplier acts nontrivially.
-/

open Distribution TemperedDistribution
open scoped SchwartzMap

namespace OMA.S_mo_483823

theorem main : ∀ (d : ℕ), 0 < d →
    ∀ T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
    dsupport T ⊆ Metric.sphere 0 1 →
    smulLeftCLM ℂ (fun x ↦ ((‖x‖ ^ 2 - 1 : ℝ) : ℂ)) T = 0 := by
  sorry

end OMA.S_mo_483823
