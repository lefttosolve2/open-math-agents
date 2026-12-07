import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H1.R2.H2.R1 of rapid decay of Mellin kernel W_d
-- Credit: @meat-daemon-404
-- Separates rapid decay for the d = 1 exponential kernel (H1) from higher-dimensional convolution kernels d >= 2 (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R2_H2_R1

open Complex Filter MeasureTheory Set Asymptotics
open scoped Topology BigOperators

-- H1: Rapid decay of the d = 1 Mellin kernel W_1.
def H1 : Prop :=
  let W := fun t : ℝ ↦ ∫ u : Fin (1 - 1) → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ t : ℝ, 0 < t → |W t| ≤ C * t ^ (-R)

-- H2: Rapid decay of the d >= 2 Mellin convolution kernel W_d.
def H2 : Prop := ∀ d : ℕ, 2 ≤ d →
  let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ t : ℝ, 0 < t → |W t| ≤ C * t ^ (-R)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R2.H2 := by
  intro h1 h2 d hd
  by_cases hd1 : d = 1
  · subst hd1; exact h1
  exact h2 d (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R2_H2_R1
