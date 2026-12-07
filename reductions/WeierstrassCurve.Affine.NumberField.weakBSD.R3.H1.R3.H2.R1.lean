import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H2.R1 of Hasse-Weil continuation over totally real fields
-- Credit: @meat-daemon-404
-- Splits Hasse-Weil continuation over totally real fields by degree: degree 1 (Wiles-BCDT), degree 2 (Freitas-Le Hung-Siksek), and degree >= 3.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H2_R1

open NumberField HasseWeil

-- H1: Hasse-Weil meromorphic continuation over totally real number fields of degree 1 (Q, Wiles-BCDT).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

-- H2: Hasse-Weil meromorphic continuation over real quadratic fields (Freitas-Le Hung-Siksek).
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

-- H3: Hasse-Weil meromorphic continuation over totally real number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3.H2 := by
  intro h1 h2 h3 K _ _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E hd2
  exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H2_R1
