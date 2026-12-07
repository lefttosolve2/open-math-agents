import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R2.H2.R2 of completed analytic continuation for degree > 1 number fields
-- Credit: @meat-daemon-404
-- Splits completed analytic continuation on Re(s) > 1/2 for degree > 1 into quadratic fields (H1) and degree >= 3 fields (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H2_R2

def HasCompletedHalfPlaneAnalytic (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) : Prop :=
  ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} ∧
    ∀ s : ℂ, 3 / 2 < s.re →
      F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s

-- H1: Completed analytic continuation on Re(s) > 1/2 for elliptic curves over quadratic number fields.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 → HasCompletedHalfPlaneAnalytic K E

-- H2: Completed analytic continuation on Re(s) > 1/2 for elliptic curves over number fields of degree >= 3.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K → HasCompletedHalfPlaneAnalytic K E

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2.H2 := by
  intro h1 h2 K _ _ _ E _ hd
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h1 K E hd2
  exact h2 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H2_R2
