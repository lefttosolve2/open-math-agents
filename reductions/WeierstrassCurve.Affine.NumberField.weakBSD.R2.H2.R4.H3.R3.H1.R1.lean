import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H3.R3.H1.R1 of abscissaOfAbsConv < 2 over number fields
-- Credit: @meat-daemon-404
-- Splits LSeries.abscissaOfAbsConv < 2 over number fields by field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R3_H1_R1

-- H1: Abscissa of absolute convergence < 2 over degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    LSeries.abscissaOfAbsConv (fun n => (E.LFunction n : ℂ)) < (2 : ℂ).re

-- H2: Abscissa of absolute convergence < 2 over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    LSeries.abscissaOfAbsConv (fun n => (E.LFunction n : ℂ)) < (2 : ℂ).re

-- H3: Abscissa of absolute convergence < 2 over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    LSeries.abscissaOfAbsConv (fun n => (E.LFunction n : ℂ)) < (2 : ℂ).re

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R3.H1 := by
  intro h1 h2 h3 K _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E hd2
  exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R3_H1_R1
