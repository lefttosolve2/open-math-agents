import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1.H2.R2 of independent rational points from positive analytic rank
-- Credit: @meat-daemon-404
-- Splits existence of n linearly independent points at analytic rank n > 0 into rank 1 (Gross-Zagier, H1) and higher analytic rank n >= 2 (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R2

-- H1: Analytic rank 1 supplies a single linearly independent rational point over K (Gross-Zagier).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = (1 : WithTop ℤ) →
    ∃ P : Fin 1 → E.Point, LinearIndependent ℤ P

-- H2: Higher analytic rank n >= 2 supplies n linearly independent rational points over K.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ n : ℕ, 2 ≤ n → meromorphicOrderAt L 1 = (n : WithTop ℤ) →
    ∃ P : Fin n → E.Point, LinearIndependent ℤ P

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L hL n hn hord
  by_cases hn1 : n = 1
  · subst hn1; exact h1 K E L hL hord
  exact h2 K E L hL n (by omega) hord

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R2
