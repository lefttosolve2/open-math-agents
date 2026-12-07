import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R2.H1.R1 of analytic completed L-function for degree 1 number fields
-- Credit: @meat-daemon-404
-- Splits analytic continuation of the completed L-function on Re(s) > 1/2 for degree-1 fields into CM j in {0, 1728} (Deuring, H1) and generic j (Wiles-BCDT, H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H1_R1

def HasCompletedHalfPlaneAnalytic (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) : Prop :=
  ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} ∧
    ∀ s : ℂ, 3 / 2 < s.re →
      F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s

-- H1: Completed analytic continuation on Re(s) > 1/2 for degree-1 fields with j-invariant 0 or 1728 (Deuring).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 → (E.j = 0 ∨ E.j = 1728) →
    HasCompletedHalfPlaneAnalytic K E

-- H2: Completed analytic continuation on Re(s) > 1/2 for degree-1 fields with generic j-invariant (Wiles-BCDT).
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 → E.j ≠ 0 → E.j ≠ 1728 →
    HasCompletedHalfPlaneAnalytic K E

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2.H1 := by
  intro h1 h2 K _ _ _ E _ hd1
  by_cases hj0 : E.j = 0
  · exact h1 K E hd1 (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 K E hd1 (Or.inr hj1728)
  exact h2 K E hd1 hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R2_H1_R1
