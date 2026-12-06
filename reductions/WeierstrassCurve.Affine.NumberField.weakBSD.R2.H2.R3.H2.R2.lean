import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H2.R2 of analytic rank <= algebraic rank + 1 over number fields
-- Credit: @meat-daemon-404
-- Stratifies a <= rank(E(K)) + 1 by algebraic rank: rank 0 (a <= 1, H1), rank 1 (a <= 2, H2), and rank >= 2 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R2

-- H1: For rank 0 elliptic curves over number fields, analytic rank at s = 1 is at most 1.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 0 →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a → a ≤ 1

-- H2: For rank 1 elliptic curves over number fields, analytic rank at s = 1 is at most 2.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 1 →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a → a ≤ 2

-- H3: For elliptic curves of algebraic rank >= 2 over number fields, analytic rank <= algebraic rank + 1.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    2 ≤ Module.finrank ℤ E.Point →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a → a ≤ (Module.finrank ℤ E.Point : ℤ) + 1

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3.H2 := by
  intro h1 h2 h3 K _ _ _ E _ L hL a ha
  by_cases hr0 : Module.finrank ℤ E.Point = 0
  · have h := h1 K E L hL hr0 a ha; omega
  by_cases hr1 : Module.finrank ℤ E.Point = 1
  · have h := h2 K E L hL hr1 a ha; omega
  exact h3 K E L hL (by omega) a ha

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H2_R2
