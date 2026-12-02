import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H3.R1.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H3.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits analyticity of the Hasse-Weil L-function at `s = 1` (`0 <= ord_{s=1} L`) into two
pole-exclusion statements:
- `H1`: at most a simple pole at `s = 1` (`-1 <= a`, ruling out poles of order >= 2).
- `H2`: no simple pole at `s = 1` (`a != -1`, ruling out a nonzero residue at `s = 1`).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1_H1_R1

/-- At most a simple pole at `s = 1` (no pole of order 2 or higher). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a → (-1 : ℤ) ≤ a

/-- No simple pole at `s = 1` (`ord_{s=1} L != -1`). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a → a ≠ -1

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1.H1 := by
  intro h1 h2 K _ _ _ E _ L hL a ha
  have hge : (-1 : ℤ) ≤ a := h1 K E L hL a ha
  have hne : a ≠ -1 := h2 K E L hL a ha
  omega

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1_H1_R1
