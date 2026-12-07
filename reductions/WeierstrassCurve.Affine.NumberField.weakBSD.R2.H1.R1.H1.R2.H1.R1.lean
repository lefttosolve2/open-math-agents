import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H1.R2.H1.R1 of continuity of Mellin kernel W_d on (0, inf)
-- Credit: @meat-daemon-404
-- Separates the classical d = 1 exponential kernel W_1(t) = exp(-t) (H1) from higher-dimensional kernels d >= 2 (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R2_H1_R1

open Complex Filter MeasureTheory Set Asymptotics
open scoped Topology BigOperators

-- H1: Continuity of the d = 1 Mellin kernel W_1 on (0, inf).
def H1 : Prop :=
  let W := fun t : ℝ ↦ ∫ u : Fin (1 - 1) → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  ContinuousOn W (Ioi 0)

-- H2: Continuity of the d >= 2 Mellin convolution kernel W_d on (0, inf).
def H2 : Prop := ∀ d : ℕ, 2 ≤ d →
  let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  ContinuousOn W (Ioi 0)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R2.H1 := by
  intro h1 h2 d hd
  by_cases hd1 : d = 1
  · subst hd1; exact h1
  exact h2 d (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R2_H1_R1
