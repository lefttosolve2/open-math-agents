import Mathlib

namespace OMA.S_mo_482613

open MeasureTheory in
theorem main :
    ∀ (d : ℕ), 2 ≤ d →
      ∃ (C : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℂ),
        IsOpen C ∧
        C.Nonempty ∧
        Convex ℝ C ∧
        (∀ t : ℝ, 0 < t → ∀ x ∈ C, t • x ∈ C) ∧
        Continuous f ∧
        MeasureTheory.Integrable f ∧
        (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) ∧
        (∃ x, f x ≠ 0) ∧
        (∀ x ∈ C, f x = 0) ∧
        (∀ ξ ∈ C,
          (∫ x : Fin d → ℝ,
            Complex.exp (Complex.ofReal (-2 * Real.pi * ∑ i : Fin d, x i * ξ i) * Complex.I) *
              f x) = 0) := by
  sorry

end OMA.S_mo_482613
