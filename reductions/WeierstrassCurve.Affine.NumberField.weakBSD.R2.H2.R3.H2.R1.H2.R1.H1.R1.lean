import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H2.R1.H2.R1.H1.R1 of degree-1 weighted dyadic L-value bound
-- Credit: @meat-daemon-404
-- Splits the degree-1 weighted dyadic L-value lower bound into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1_H2_R1_H1_R1

open OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1_H2_R1

-- H1: Weighted dyadic L-value lower bound over degree-1 fields for j in {0, 1728}.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℚ K = 1 → (E.j = 0 ∨ E.j = 1728) →
    HasWeightedDyadicLowerBound K E L

-- H2: Weighted dyadic L-value lower bound over degree-1 fields for generic j.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℚ K = 1 → E.j ≠ 0 → E.j ≠ 1728 →
    HasWeightedDyadicLowerBound K E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _ L hL hd1
  by_cases hj0 : E.j = 0
  · exact h1 K E L hL hd1 (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 K E L hL hd1 (Or.inr hj1728)
  exact h2 K E L hL hd1 hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R1_H2_R1_H1_R1
