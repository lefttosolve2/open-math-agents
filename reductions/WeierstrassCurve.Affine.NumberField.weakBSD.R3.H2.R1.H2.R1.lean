import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R1.H2.R1 of sequence growth bound near s = 1
-- Credit: @meat-daemon-404
-- Factors boundedness of t^(1 - rank) * L(1 + t) along t = 1/(n+1) into meromorphic order >= rank - 1 (H1) and a complex-analytic order bound lemma (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H2_R1

open Filter

-- H1: Analytic rank at s = 1 is at least algebraic rank minus 1 over number fields.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (((Module.finrank ℤ E.Point : ℤ) - 1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt L 1

-- H2: Complex-analytic lemma: meromorphic order >= r - 1 at 1 implies t^(1 - r) * L(1 + t) is bounded along t = 1/(n+1).
def H2 : Prop :=
  ∀ (L : ℂ → ℂ) (r : ℕ),
    MeromorphicAt L 1 →
    (((r : ℤ) - 1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt L 1 →
    ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
      let t := 1 / ((n : ℂ) + 1)
      ‖t ^ (1 - (r : ℤ)) * L (1 + t)‖ ≤ C

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L hL
  exact h2 L (Module.finrank ℤ E.Point) (hL.1 1) (h1 K E L hL)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H2_R1
