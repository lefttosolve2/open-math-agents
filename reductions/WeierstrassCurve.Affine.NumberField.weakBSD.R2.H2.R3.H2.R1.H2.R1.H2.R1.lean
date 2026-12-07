import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H2.R1.H2.R1.H2.R1 of quadratic weighted dyadic L-value bound
-- Credit: @meat-daemon-404
-- Splits the quadratic weighted dyadic L-value lower bound into real quadratic (H1) and imaginary quadratic (H2) fields.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1_H2_R1_H2_R1

open NumberField OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1_H2_R1

-- H1: Weighted dyadic L-value lower bound over real quadratic fields.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℚ K = 2 → IsTotallyReal K →
    HasWeightedDyadicLowerBound K E L

-- H2: Weighted dyadic L-value lower bound over imaginary quadratic fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℚ K = 2 → ¬ IsTotallyReal K →
    HasWeightedDyadicLowerBound K E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L hL hd2
  by_cases htr : IsTotallyReal K
  · exact h1 K E L hL hd2 htr
  exact h2 K E L hL hd2 htr

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1_H2_R1_H2_R1
