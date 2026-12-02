import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R2.H2.R1.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R2.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the one-sided weak BSD inequality (`finrank ℤ E(K) ≤ ord_{s=1} L(E, s)`) into
rank-zero holomorphicity and positive-rank central vanishing:
- `H1`: rank-zero curves have nonnegative central order (`0 ≤ meromorphicOrderAt L 1`).
- `H2`: positive-rank curves (`1 ≤ finrank ℤ E(K)`) satisfy `finrank ℤ E(K) ≤ meromorphicOrderAt L 1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1_H2_R2

/-- Curves of Mordell-Weil rank zero have no pole of the Hasse-Weil L-function at `s = 1`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.«Point» = 0 →
    (0 : WithTop ℤ) ≤ meromorphicOrderAt L 1

/-- Curves of positive Mordell-Weil rank satisfy the one-sided weak BSD inequality. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    1 ≤ Module.finrank ℤ E.«Point» →
    (Module.finrank ℤ E.«Point» : WithTop ℤ) ≤ meromorphicOrderAt L 1

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1.H2 := by
  intro hzero hpos K _ _ _ E _ L hL
  by_cases hr : Module.finrank ℤ E.«Point» = 0
  · rw [hr]
    simpa using hzero K E L hL hr
  · have hr1 : 1 ≤ Module.finrank ℤ E.«Point» := Nat.pos_of_ne_zero hr
    exact hpos K E L hL hr1

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1_H2_R2
