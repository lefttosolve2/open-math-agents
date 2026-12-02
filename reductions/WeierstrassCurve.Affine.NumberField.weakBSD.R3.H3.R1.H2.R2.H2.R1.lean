import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1.H2.R2.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1.H2.R2.H2
-- Credit: @LiJiaHua1024

/-!
Splits the higher analytic rank lower bound (`2 ≤ n → n ≤ finrank ℤ E(K)`) by the parity
of the central vanishing order `n`, reflecting the functional-equation root-number sign:
- `H1`: even higher analytic rank (`2 ≤ n` and `Even n`, root number `+1`).
- `H2`: odd higher analytic rank (`3 ≤ n` and `Odd n`, root number `-1`).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R2_H2_R1

/-- Even higher central order (`2 ≤ n`, `Even n`) is bounded above by the Mordell-Weil rank. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ n : ℕ, 2 ≤ n → Even n → meromorphicOrderAt L 1 = (n : WithTop ℤ) →
      n ≤ Module.finrank ℤ E.«Point»

/-- Odd higher central order (`3 ≤ n`, `Odd n`) is bounded above by the Mordell-Weil rank. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ n : ℕ, 3 ≤ n → Odd n → meromorphicOrderAt L 1 = (n : WithTop ℤ) →
      n ≤ Module.finrank ℤ E.«Point»

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R2.H2 := by
  intro heven hodd K _ _ _ E _ L hL n hn horder
  rcases Nat.even_or_odd n with hne | hno
  · exact heven K E L hL n hn hne horder
  · have h3 : 3 ≤ n := by
      obtain ⟨k, hk⟩ := hno
      omega
    exact hodd K E L hL n h3 hno horder

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R2_H2_R1
