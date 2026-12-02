import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H3.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H3.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the low-order (`0 ≤ a ≤ 1`) weak BSD rank upper bound `rank E(K) ≤ a + 1`
over number fields into its two classical arithmetic regimes:
- `H1`: Analytic rank `0` (`meromorphicOrderAt L 1 = 0`), giving `rank E(K) ≤ 1`.
- `H2`: Analytic rank `1` (`meromorphicOrderAt L 1 = 1`), giving `rank E(K) ≤ 2`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1_H2_R1

/-- Analytic rank-0 upper bound: non-vanishing at `s = 1` implies `rank E(K) ≤ 1`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = ((0 : ℤ) : WithTop ℤ) →
    (Module.finrank ℤ E.«Point» : ℤ) ≤ 1

/-- Analytic rank-1 upper bound: a simple zero at `s = 1` implies `rank E(K) ≤ 2`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = ((1 : ℤ) : WithTop ℤ) →
    (Module.finrank ℤ E.«Point» : ℤ) ≤ 2

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1.H2 := by
  intro h0 h1 K _ _ _ E _ L hL a ha hge hle
  have hcases : a = 0 ∨ a = 1 := by omega
  rcases hcases with rfl | rfl
  · have h := h0 K E L hL ha
    omega
  · have h := h1 K E L hL ha
    omega

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1_H2_R1
