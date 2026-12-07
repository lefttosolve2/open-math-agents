import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1.H2.R3.H1.R1 of L^2 regularity and first moment of F
-- Credit: @meat-daemon-404
-- Splits L^2 regularity and first moment of F by number field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R3_H1_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups

-- H1: L^2 regularity and first moment of F over degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    let F := fun t : ℝ ↦ (Real.exp t : ℂ) * θ (Real.exp t)
    Continuous F ∧ Integrable (fun t : ℝ ↦ ‖F t‖^2) ∧
      Integrable (fun t : ℝ ↦ t * ‖F t‖^2)

-- H2: L^2 regularity and first moment of F over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    let F := fun t : ℝ ↦ (Real.exp t : ℂ) * θ (Real.exp t)
    Continuous F ∧ Integrable (fun t : ℝ ↦ ‖F t‖^2) ∧
      Integrable (fun t : ℝ ↦ t * ‖F t‖^2)

-- H3: L^2 regularity and first moment of F over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    let F := fun t : ℝ ↦ (Real.exp t : ℂ) * θ (Real.exp t)
    Continuous F ∧ Integrable (fun t : ℝ ↦ ‖F t‖^2) ∧
      Integrable (fun t : ℝ ↦ t * ‖F t‖^2)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R3.H1 := by
  intro h1 h2 h3 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E hd2
  exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R3_H1_R1
