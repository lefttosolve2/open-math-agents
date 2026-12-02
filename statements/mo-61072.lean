import Mathlib
/-! # Smooth extension of the harmonic extension from the circle
https://mathoverflow.net/questions/61072 -/
namespace OMA.S_mo_61072
noncomputable def circlePt (t : ℝ) : ℂ := ⟨Real.cos t, Real.sin t⟩
noncomputable def poisson (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 * Real.pi : ℝ)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi,
    ((1 - ‖z‖ ^ 2) / ‖circlePt t - z‖ ^ 2) • h (circlePt t)
theorem main : ∀ (r : ℕ) (h : ℂ → ℂ), ContDiff ℝ r (h ∘ circlePt) →
    ∃ (U : Set ℂ) (F : ℂ → ℂ), IsOpen U ∧ Metric.closedBall 0 1 ⊆ U ∧
    ContDiffOn ℝ (⊤ : ℕ∞) F U ∧ Set.EqOn F (poisson h) (Metric.ball 0 1) ∧
    Set.EqOn F h (Metric.sphere 0 1) := by sorry
end OMA.S_mo_61072
