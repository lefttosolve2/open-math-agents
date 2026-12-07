import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H3.R1 of Hasse-Weil continuation over CM fields
-- Credit: @meat-daemon-404
-- Splits Hasse-Weil continuation over CM fields into degree <= 2 (imaginary quadratic, Allen-Khare-Thorne) and degree >= 3.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H3_R1

open NumberField HasseWeil

-- H1: Hasse-Weil meromorphic continuation over CM number fields of degree <= 2 (imaginary quadratic fields).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K ≤ 2 →
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

-- H2: Hasse-Weil meromorphic continuation over CM number fields of degree >= 3.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3.H3 := by
  intro h1 h2 K _ _ _ _ E _
  by_cases hd2 : Module.finrank ℚ K ≤ 2
  · exact h1 K E hd2
  exact h2 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H3_R1
