import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-! Split real analyticity of the unscaled elliptic theta profile on the positive
real axis into the bounded small-argument interval (0, 1] and the large-argument
ray (1, +inf). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1_H1_R1

open MeasureTheory

/-- Real analyticity of the unscaled theta profile on the small-argument interval (0, 1]. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∀ x : ℝ, 0 < x → x ≤ 1 → AnalyticAt ℝ θ x

/-- Real analyticity of the unscaled theta profile on the large-argument ray (1, +inf). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∀ x : ℝ, 1 < x → AnalyticAt ℝ θ x

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _
  dsimp only
  intro x hx
  by_cases hx1 : x ≤ 1
  · exact h1 K E x hx hx1
  · exact h2 K E x (lt_of_not_ge hx1)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1_H1_R1
