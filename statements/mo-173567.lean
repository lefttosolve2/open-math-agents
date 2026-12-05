import Mathlib

namespace OMA.S_mo_173567

/-- The geometric shape of domains of flows.
Source: https://mathoverflow.net/questions/173567

Test the suggested sufficiency already on the smooth manifold `ℝ`. The
conclusion asks only for the time-domain law of a maximal flow: after flowing
from `x` for time `t`, the time fiber at the reached point is the original
fiber translated by `-t`. Indeed, time translation gives another maximal
integral curve and uniqueness identifies it with the curve from that point.
Thus a disproof even of this weakened sufficiency rules out realization by a
smooth vector field. Values of `φ` off the proposed domain are irrelevant. -/
theorem main :
    ∀ U : Set (ℝ × ℝ), IsOpen U →
      (∀ x : ℝ, (x, 0) ∈ U) →
      (∀ x : ℝ, Set.OrdConnected {t : ℝ | (x, t) ∈ U}) →
      (¬ ∃ ε : ℝ, 0 < ε ∧ ∀ x t : ℝ, |t| < ε → (x, t) ∈ U) →
      ∃ φ : ℝ → ℝ → ℝ, ∀ x t : ℝ, (x, t) ∈ U →
        ∀ s : ℝ, ((φ x t, s) ∈ U ↔ (x, t + s) ∈ U) := by
  sorry

end OMA.S_mo_173567
