import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R4 of Hasse-Weil continuation over number fields
-- Credit: @meat-daemon-404
-- Splits Hasse-Weil meromorphic continuation by field degree: [K:Q] <= 2 (Wiles / Freitas-Le Hung-Siksek) vs [K:Q] >= 3.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R4

open HasseWeil

-- H1: Hasse-Weil meromorphic continuation for elliptic curves over number fields of degree <= 2.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K ≤ 2 →
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

-- H2: Hasse-Weil meromorphic continuation for elliptic curves over number fields of degree >= 3.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2.H1 := by
  intro h1 h2 K _ _ _ E _
  by_cases hdeg : Module.finrank ℚ K ≤ 2
  · exact h1 K E hdeg
  · exact h2 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R4
