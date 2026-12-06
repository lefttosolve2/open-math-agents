import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H3.R1 of algebraic rank <= analytic rank + 1 over number fields
-- Credit: @meat-daemon-404
-- Stratifies rank(E(K)) <= a + 1 into low algebraic rank <= 1 (H1, follows from holomorphy a >= 0) and higher algebraic rank >= 2 (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1

-- H1: For elliptic curves of algebraic rank <= 1 over number fields, rank(E(K)) <= a + 1.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point ≤ 1 →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a →
      (Module.finrank ℤ E.Point : ℤ) ≤ a + 1

-- H2: For elliptic curves of algebraic rank >= 2 over number fields, rank(E(K)) <= a + 1.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    2 ≤ Module.finrank ℤ E.Point →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a →
      (Module.finrank ℤ E.Point : ℤ) ≤ a + 1

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3.H3 := by
  intro h1 h2 K _ _ _ E _ L hL a ha
  by_cases hr1 : Module.finrank ℤ E.Point ≤ 1
  · exact h1 K E L hL hr1 a ha
  · exact h2 K E L hL (by omega) a ha

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1
