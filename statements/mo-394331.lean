import Mathlib

/-!
# Constant exterior potential need not imply constant boundary distance
Source: https://mathoverflow.net/questions/394331

A counterexample to the proposed implication in dimension N = 1 (so the
Euclidean space is ℝ). Even with Ω and U open and U nonempty, and with all
of the exterior integrals integrable and equal, the distance to ∂Ω need
not be constant on ∂U. The question imposes no boundedness or boundary
regularity assumption on Ω.
-/

namespace OMA.S_mo_394331

open Set Metric MeasureTheory

theorem main :
    ∃ (α : ℝ) (Ω U : Set ℝ),
      0 < α ∧ IsOpen Ω ∧ IsOpen U ∧ U.Nonempty ∧ U ⊆ Ω ∧
      (∀ x ∈ frontier U,
        IntegrableOn (fun z : ℝ => |x - z| ^ (-(1 : ℝ) - α)) Ωᶜ) ∧
      (∃ c : ℝ, ∀ x ∈ frontier U,
        (∫ z in Ωᶜ, |x - z| ^ (-(1 : ℝ) - α)) = c) ∧
      ¬ (∃ d : ℝ, ∀ x ∈ frontier U,
        infDist x (frontier Ω) = d) := by
  sorry

end OMA.S_mo_394331
