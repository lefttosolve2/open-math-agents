import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H3.R1.H2.R2 of analytic rank <= algebraic rank for positive analytic rank
-- Credit: @meat-daemon-404
-- Splits m <= rank for m > 0 into analytic rank 1 (Gross-Zagier, H1) and higher analytic rank m >= 2 (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1_H2_R2

open WeierstrassCurve

-- H1: Analytic rank 1 implies algebraic rank >= 1 over number fields (Gross-Zagier).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = (1 : WithTop ℤ) →
    (1 : ℤ) ≤ (Module.finrank ℤ E.Point : ℤ)

-- H2: Higher analytic rank m >= 2 implies m <= algebraic rank over number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ m : ℤ, 2 ≤ m → meromorphicOrderAt L 1 = (m : WithTop ℤ) →
    m ≤ (Module.finrank ℤ E.Point : ℤ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L hL m hm hord
  by_cases hm1 : m = 1
  · subst hm1; exact h1 K E L hL hord
  exact h2 K E L hL m (by omega) hord

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R1_H2_R2
