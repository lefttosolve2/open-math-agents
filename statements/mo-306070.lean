import Mathlib

/-!
# Does there exist a Banach space $E$ with $L(E)$ separable?

Source: https://mathoverflow.net/questions/306070
Credit: @nlhoahiep

Question, as the source states it: "The title says it all. Does there exist a (separable,
infinite-dimensional) Banach space $E$ with the normed space $L(E)$ of bounded, linear operators
thereon separable?"

Conventions (standard readings, none stated otherwise in the source):
* Scalar field: real Banach spaces (`NormedAddCommGroup E`, `NormedSpace ℝ E`, `CompleteSpace E`);
  the source does not specify real versus complex.
* Infinite-dimensionality is `¬ FiniteDimensional ℝ E` (which also rules out the trivial space).
* Separability is `TopologicalSpace.SeparableSpace`, i.e., existence of a countable dense subset.
  We include `TopologicalSpace.SeparableSpace E` explicitly to match the source wording (though
  for nonzero `E` it is already implied by separability of `E →L[ℝ] E`).
* The normed space $L(E)$ of bounded linear operators on $E$ is `E →L[ℝ] E` (`ContinuousLinearMap`),
  whose `TopologicalSpace` instance in Mathlib is the operator-norm topology
  (`ContinuousLinearMap.toNormedAddCommGroup`).
* Every separable Banach space has cardinality at most continuum (each point is the limit of a
  sequence in a countable dense subset), so quantifying over `E : Type` loses no generality.

`main` states the positive answer.
-/

namespace OMA.S_mo_306070

theorem main :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      CompleteSpace E ∧
      TopologicalSpace.SeparableSpace E ∧
      ¬ FiniteDimensional ℝ E ∧
      TopologicalSpace.SeparableSpace (E →L[ℝ] E) := by
  sorry

end OMA.S_mo_306070
