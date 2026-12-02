import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-! Split the abscissa-of-absolute-convergence bound for elliptic curve
L-series over number fields of degree greater than one into quadratic number
fields (degree two) and higher-degree number fields (degree at least three). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R1_H1_R1

/-- Abscissa of absolute convergence bound at 3 for elliptic curve L-series
over quadratic number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    LSeries.abscissaOfAbsConv (fun n ↦ (E.LFunction n : ℂ)) ≤ ((3 : ℝ) : EReal)

/-- Abscissa of absolute convergence bound at 3 for elliptic curve L-series
over number fields of degree at least three. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    LSeries.abscissaOfAbsConv (fun n ↦ (E.LFunction n : ℂ)) ≤ ((3 : ℝ) : EReal)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _ hd
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h1 K E hd2
  · exact h2 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R1_H1_R1
