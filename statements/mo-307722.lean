import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Bases
import Mathlib.Topology.Connected.PathConnected

/-!
# A relative Kuiper theorem

Source: https://mathoverflow.net/questions/307722

Let `(H₀, ⟨·, ·⟩₀)` be a real separable infinite-dimensional Hilbert space, and let
`(H₁, ⟨·, ·⟩₁)` be a real separable Hilbert space admitting a dense compact continuous linear
inclusion `ι : H₁ →L[ℝ] H₀`. For `j ∈ {0, 1}`, let `L(H_j)` be the Banach space of bounded linear
operators `H_j → H_j` with the operator norm topology, and let `GL(H_j)` and `O(H_j)` be the
groups of invertible and orthogonal transformations in `L(H_j)`, respectively.

We embed `O(H₀) ∩ GL(H₁)` into `L(H₀) × L(H₁)` via `A ↦ (A, A|_{H₁})`. The subspace topology from
`L(H₀) × L(H₁)` (whose product norm is `max ‖A₀‖ ‖A₁‖`) agrees with the sum-of-norms topology
`‖A₀‖_{L(H₀)} + ‖A₁‖_{L(H₁)}`. The problem asks whether `O(H₀) ∩ GL(H₁)` is path-connected (or
even contractible); we state path-connectedness of `O(H₀) ∩ GL(H₁)`, adding the standard
infinite-dimensionality assumption `¬ FiniteDimensional ℝ H₀` implicit in comparing with the
Putnam-Wintner and Kuiper theorems.
-/

namespace OMA.S_mo_307722

/-- The group `O(H₀) ∩ GL(H₁)` realized as the subset of `L(H₀) × L(H₁)` consisting of pairs
`(A₀, A₁)` with `A₀ ∈ O(H₀)`, `A₁ ∈ GL(H₁)`, and `A₀ ∘ ι = ι ∘ A₁`. Its subspace topology equals
the norm topology induced by `‖A₀‖_{L(H₀)} + ‖A₁‖_{L(H₁)}`. -/
def relOrthSet {H₀ H₁ : Type} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] (ι : H₁ →L[ℝ] H₀) :
    Set ((H₀ →L[ℝ] H₀) × (H₁ →L[ℝ] H₁)) :=
  {p | (∃ A₀ : H₀ ≃ₗᵢ[ℝ] H₀, p.1 = A₀.toLinearIsometry.toContinuousLinearMap) ∧
       (∃ A₁ : H₁ ≃L[ℝ] H₁, p.2 = A₁.toContinuousLinearMap) ∧
       ∀ x : H₁, p.1 (ι x) = ι (p.2 x)}

/-- Question: Is `O(H₀) ∩ GL(H₁)` always path-connected (in the sum-of-operator-norms topology)
for a dense compact inclusion `ι : H₁ →L[ℝ] H₀` of infinite-dimensional real separable Hilbert
spaces? -/
theorem main :
    ∀ (H₀ : Type) [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
      [CompleteSpace H₀] [TopologicalSpace.SeparableSpace H₀]
      (H₁ : Type) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
      [CompleteSpace H₁] [TopologicalSpace.SeparableSpace H₁]
      (ι : H₁ →L[ℝ] H₀),
      ¬ FiniteDimensional ℝ H₀ →
      Function.Injective ι →
      DenseRange ι →
      IsCompactOperator ι →
      IsPathConnected (relOrthSet ι) := by
  sorry

end OMA.S_mo_307722
