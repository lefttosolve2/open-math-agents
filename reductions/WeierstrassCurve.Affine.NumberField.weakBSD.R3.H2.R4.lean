import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R4 of algebraic rank <= analytic rank over number fields
-- Credit: @meat-daemon-404
-- Stratifies the lower bound rank(E(K)) <= ord_{s=1} L(E, s) by algebraic rank: rank 0 (holomorphy at s=1), rank 1, and rank >= 2.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R4

-- H1: For rank 0 elliptic curves over number fields, L(E, s) has no pole at s = 1 (order >= 0).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 0 →
    (0 : WithTop ℤ) ≤ meromorphicOrderAt L 1

-- H2: For rank 1 elliptic curves over number fields, L(E, s) vanishes at s = 1 (order >= 1).
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 1 →
    (1 : WithTop ℤ) ≤ meromorphicOrderAt L 1

-- H3: For elliptic curves of algebraic rank >= 2 over number fields, ord_{s=1} L(E, s) >= rank(E(K)).
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    2 ≤ Module.finrank ℤ E.Point →
    (Module.finrank ℤ E.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.H2 := by
  intro h1 h2 h3 K _ _ _ E _ L hL
  by_cases hr0 : Module.finrank ℤ E.Point = 0
  · simpa [hr0] using h1 K E L hL hr0
  by_cases hr1 : Module.finrank ℤ E.Point = 1
  · simpa [hr1] using h2 K E L hL hr1
  exact h3 K E L hL (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R4
