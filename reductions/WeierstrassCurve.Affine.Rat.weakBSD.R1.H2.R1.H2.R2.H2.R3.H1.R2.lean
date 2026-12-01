import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R3.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2.H2.R3.H1
-- Credit: @LiJiaHua1024

/-!
Separates the existence of a meromorphic continuation of the Hasse-Weil L-function with finite
non-negative central vanishing order from the Mordell-Weil parity conjecture:
- `H1`: existence of a meromorphic continuation `L` of `E` with finite non-negative order
  `a : ℕ` at `s = 1` (analytic continuation / holomorphy from modularity).
- `H2`: parity conjecture for any meromorphic continuation `L` of `E` with central order
  `a : ℕ`, equating `a % 2` with `Module.finrank ℤ E.Point % 2`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H1_R2

open WeierstrassCurve

/-- Existence of a meromorphic continuation with finite non-negative order at `s = 1`. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a

/-- Mordell-Weil parity conjecture: any meromorphic continuation with central order `a : ℕ`
matches the parity of the Mordell-Weil rank. -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = a →
    a % 2 = Module.finrank ℤ E.Point % 2

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3.H1 := by
  intro h1 h2 E _
  obtain ⟨L, a, hL, ha⟩ := h1 E
  exact ⟨L, a, hL, ha, h2 E L a hL ha⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3_H1_R2
