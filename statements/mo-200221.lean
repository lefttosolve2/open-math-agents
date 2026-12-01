import Mathlib

/-! Source: https://mathoverflow.net/questions/200221 -/

namespace OMA.S_mo_200221

open Metric

/-- The open unit ball is dense in the closed unit ball exactly when the
identity is a limit of elements of norm strictly below one. If all elements
of norm one are units, this is also equivalent to the open ball not being
closed. -/
theorem main : ∀ (R : Type) [NormedRing R] [NormOneClass R] [NormMulClass R],
    let U := ball (0 : R) 1
    let B := closedBall (0 : R) 1
    (closure U = B ↔ (1 : R) ∈ closure U) ∧
      ((∀ x : R, ‖x‖ = 1 → IsUnit x) →
        (closure U = B ↔ ¬ IsClosed U)) := by sorry

end OMA.S_mo_200221
