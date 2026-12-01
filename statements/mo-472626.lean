import Mathlib

/-! # Stability of analytic continuation
https://mathoverflow.net/questions/472626 -/

namespace OMA.S_mo_472626

noncomputable def weightedNorm (a γ : ℝ) (f : ℂ → ℂ) : ℝ :=
  ⨆ z : ℂ, Real.exp (-(a * ‖z‖ ^ γ)) * ‖f z‖

noncomputable def restrictZero (K : Set ℂ) (f : ℂ → ℂ) : ℂ → ℂ := by
  classical
  exact fun z => if z ∈ K then 0 else f z

def Growth (a γ : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ z, ‖f z‖ ≤ c * Real.exp (a * ‖z‖ ^ γ)

theorem main : ∀ (a γ : ℝ), 0 < a → 0 < γ →
    ∀ K : Set ℂ, IsCompact K →
    ∃ C : ℝ, 0 < C ∧ ∀ f g : ℂ → ℂ,
      Differentiable ℂ f → Differentiable ℂ g → Growth a γ f → Growth a γ g →
      weightedNorm a γ (f - g) ≤
        C * weightedNorm a γ (restrictZero K f - restrictZero K g) := by sorry

end OMA.S_mo_472626
