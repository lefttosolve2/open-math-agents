import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1.H2.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the construction of `n` linearly independent rational points from positive central
order `n` of a Hasse-Weil L-function by the parity of `n` (root-number sign dichotomy):
- `H1`: odd positive analytic rank (`Odd n`, root number `-1`).
- `H2`: positive even analytic rank (`0 < n` and `Even n`, root number `+1`).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R3

/-- Odd positive central order supplies `n` linearly independent rational points. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ n : ℕ, Odd n → meromorphicOrderAt L 1 = (n : WithTop ℤ) →
      ∃ P : Fin n → E.«Point», LinearIndependent ℤ P

/-- Positive even central order supplies `n` linearly independent rational points. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ n : ℕ, 0 < n → Even n → meromorphicOrderAt L 1 = (n : WithTop ℤ) →
      ∃ P : Fin n → E.«Point», LinearIndependent ℤ P

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1.H2 := by
  intro hodd heven K _ _ _ E _ L hL n hn horder
  rcases Nat.even_or_odd n with hne | hno
  · exact heven K E L hL n hn hne horder
  · exact hodd K E L hL n hno horder

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R3
