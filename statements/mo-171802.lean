import Mathlib

/-!
# Sequential finite-rank approximation through a separable space

Source: https://mathoverflow.net/questions/171802
Credit: @marcusbuffett
-/

namespace OMA.S_mo_171802

open scoped BigOperators

open Filter Topology
open scoped NNReal

universe u

/-- A factorization through a separable Banach space with the bounded
approximation property suffices for bounded sequential finite-rank
approximation in the strong operator topology. In particular, the range
space can be separable with this property while the domain is nonseparable. -/
theorem main : ∀ (X Y E : Type u)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (A : X →L[ℝ] E) (B : E →L[ℝ] Y) (T : X →L[ℝ] Y) (C : ℝ≥0),
    T = B.comp A →
    (∀ (s : Finset E) (ε : ℝ), 0 < ε → ∃ R : E →L[ℝ] E,
      FiniteDimensional ℝ R.toLinearMap.range ∧ ‖R‖₊ ≤ C ∧ ∀ x ∈ s, dist (R x) x < ε) →
    ∃ S : ℕ → (X →L[ℝ] Y),
      (∀ n, FiniteDimensional ℝ (S n).toLinearMap.range ∧ ‖S n‖ ≤ ‖B‖ * C * ‖A‖) ∧
      ∀ x : X, Tendsto (fun n => S n x) atTop (𝓝 (T x)) := by
  sorry

end OMA.S_mo_171802
