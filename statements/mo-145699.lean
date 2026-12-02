import Mathlib

namespace OMA.S_mo_145699

open Filter Topology
open scoped BigOperators

/--
Title: Beurling density and interpolation (a counterexample to the unrestricted formulation)
Source: https://mathoverflow.net/questions/145699

The product in the question is not defined for every set of points of the real line.
Already for the nonnegative integers, its value at `z = -1` has partial products
`2, 3, 4, ...`, and hence has no finite limit.
-/
noncomputable def partialProduct (N : ℕ) : ℝ :=
  ∏ k ∈ Finset.range N, (1 + 1 / (k + 1 : ℝ))

theorem main : ¬ ∃ L : ℝ, Tendsto partialProduct atTop (𝓝 L) := by
  sorry

end OMA.S_mo_145699
