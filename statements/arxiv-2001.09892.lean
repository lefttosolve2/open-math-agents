import Mathlib

/-!
# The rescaled fractional kernel tail vanishes

Claudia Bucur and Marco Squassina,
*An asymptotic expansion for the fractional p-Laplacian and for gradient
dependent nonlocal operators*, equation (A.2) of Proposition A.1.
https://arxiv.org/abs/2001.09892

For a fixed positive cutoff, the mass of the kernel away from its singular
endpoint, multiplied by one minus the order parameter, tends to zero
as that parameter approaches one from below.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace OMA.S_arxiv_2001_09892

theorem main :
    ∀ r : ℝ, 0 < r →
    Tendsto (fun s : ℝ => (1 - s) *
      (∫ t in Ioi (1 + r), 1 / (t * (t ^ (2 : ℕ) - 1) ^ s)))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  sorry

end OMA.S_arxiv_2001_09892
