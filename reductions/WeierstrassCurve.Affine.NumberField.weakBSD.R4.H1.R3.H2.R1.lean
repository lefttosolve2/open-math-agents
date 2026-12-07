import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R3.H2.R1 of Hasse-Weil meromorphic continuation for degree > 1
-- Credit: @meat-daemon-404
-- Splits Hasse-Weil meromorphic continuation over number fields of degree >= 2 into quadratic fields (H1) and degree >= 3 (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3_H2_R1

-- H1: Hasse-Weil meromorphic continuation over quadratic number fields.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    Module.finrank ℚ K = 2 →
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

-- H2: Hasse-Weil meromorphic continuation over number fields of degree >= 3.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K],
    3 ≤ Module.finrank ℚ K →
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3.H2 := by
  intro h1 h2 K _ _ _ hdeg E _
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h1 K hd2 E
  exact h2 K (by omega) E

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3_H2_R1
