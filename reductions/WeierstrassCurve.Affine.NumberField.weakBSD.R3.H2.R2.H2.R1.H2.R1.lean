import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R2.H2.R1.H2.R1 of algebraic rank <= analytic rank over number fields
-- Credit: @meat-daemon-404
-- Stratifies algebraic rank <= analytic rank at s = 1 into rank 0 (holomorphy, H1), rank 1 (H2), and higher rank >= 2 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1_H2_R1

-- H1: Rank 0 elliptic curves over number fields have meromorphic order >= 0 at s = 1.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 0 →
    (0 : WithTop ℤ) ≤ meromorphicOrderAt L 1

-- H2: Rank 1 elliptic curves over number fields have meromorphic order >= 1 at s = 1.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 1 →
    (1 : WithTop ℤ) ≤ meromorphicOrderAt L 1

-- H3: Rank >= 2 elliptic curves over number fields have meromorphic order >= algebraic rank at s = 1.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    2 ≤ Module.finrank ℤ E.Point →
    (Module.finrank ℤ E.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 K _ _ _ E _ L hL
  by_cases hr0 : Module.finrank ℤ E.Point = 0
  · rw [hr0]; simpa using h1 K E L hL hr0
  by_cases hr1 : Module.finrank ℤ E.Point = 1
  · rw [hr1]; simpa using h2 K E L hL hr1
  exact h3 K E L hL (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1_H2_R1
