import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R3.H2.R1.H1.R1.H2.R1 of entire analytic continuation over quadratic fields
-- Credit: @meat-daemon-404
-- Splits entire analytic continuation over quadratic fields into real quadratic (Freitas-Le Hung-Siksek, H1) and imaginary quadratic (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H1_R1_H2_R1

open HasseWeil NumberField

-- H1: Entire analytic continuation for elliptic curves over real quadratic fields (Freitas-Le Hung-Siksek).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 → IsTotallyReal K →
    ∃ L : ℂ → ℂ, HasAnalyticContinuation E L

-- H2: Entire analytic continuation for elliptic curves over imaginary quadratic fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 → ¬ IsTotallyReal K →
    ∃ L : ℂ → ℂ, HasAnalyticContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H1_R1.H2 := by
  intro h1 h2 K _ _ _ E _ hd2
  by_cases htr : IsTotallyReal K
  · exact h1 K E hd2 htr
  exact h2 K E hd2 htr

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1_H1_R1_H2_R1
