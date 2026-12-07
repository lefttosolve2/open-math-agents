import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R3.H2.R1.H1.R1.H1.R1 of entire analytic continuation over degree-1 fields
-- Credit: @meat-daemon-404
-- Splits entire analytic continuation over degree-1 number fields (Q) into CM j in {0, 1728} (Deuring, H1) and generic j (Wiles-BCDT, H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H1_R1_H1_R1

open HasseWeil

-- H1: Entire analytic continuation over degree-1 fields with j-invariant 0 or 1728 (Deuring).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 → (E.j = 0 ∨ E.j = 1728) →
    ∃ L : ℂ → ℂ, HasAnalyticContinuation E L

-- H2: Entire analytic continuation over degree-1 fields with generic j-invariant (Wiles-BCDT).
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 → E.j ≠ 0 → E.j ≠ 1728 →
    ∃ L : ℂ → ℂ, HasAnalyticContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 K _ _ _ E _ hd1
  by_cases hj0 : E.j = 0
  · exact h1 K E hd1 (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 K E hd1 (Or.inr hj1728)
  exact h2 K E hd1 hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H1_R1_H1_R1
