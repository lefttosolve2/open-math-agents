import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H4.R4 of entire Taylor bound at s = 4 for general fields
-- Credit: @meat-daemon-404
-- Splits the entire Taylor coefficient bound at s = 4 over non-totally-real non-CM fields into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R4

open NumberField

def HasEntireTaylorBoundAtFour (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) : Prop :=
  ∀ r : NNReal, ∃ C : ℝ, ∀ n : ℕ,
    ‖LSeries (LSeries.logMul^[n] (fun k : ℕ => (E.LFunction k : ℂ))) 4 / n.factorial‖ *
      (r : ℝ) ^ n ≤ C

-- H1: Entire Taylor bound at s = 4 for curves with j in {0, 1728} over non-totally-real non-CM fields.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K → (E.j = 0 ∨ E.j = 1728) →
    HasEntireTaylorBoundAtFour K E

-- H2: Entire Taylor bound at s = 4 for generic curves over non-totally-real non-CM fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K → E.j ≠ 0 → E.j ≠ 1728 →
    HasEntireTaylorBoundAtFour K E

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3.H4 := by
  intro h1 h2 K _ _ _ E _ htr hcm
  by_cases hj0 : E.j = 0
  · exact h1 K E htr hcm (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 K E htr hcm (Or.inr hj1728)
  exact h2 K E htr hcm hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R4
