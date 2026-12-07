import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R2.H2.R1.H1.R1 of half-plane analytic L for degree > 1
-- Credit: @meat-daemon-404
-- Splits analytic continuation of E.LSeries on Re(s) > 1/2 for degree > 1 into quadratic fields (H1) and degree >= 3 (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H2_R1_H1_R1

def HasHalfPlaneAnalytic (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) : Prop :=
  ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re} ∧
    ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

-- H1: Half-plane analytic continuation on Re(s) > 1/2 over quadratic number fields.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 → HasHalfPlaneAnalytic K E

-- H2: Half-plane analytic continuation on Re(s) > 1/2 over number fields of degree >= 3.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K → HasHalfPlaneAnalytic K E

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _ hd
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h1 K E hd2
  exact h2 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H2_R1_H1_R1
