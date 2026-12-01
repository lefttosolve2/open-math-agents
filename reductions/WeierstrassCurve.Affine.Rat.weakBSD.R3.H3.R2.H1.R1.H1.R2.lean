import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H1.R1.H1.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the analytic rank 1 Gross–Zagier–Kolyvagin rank equality (`Module.finrank ℤ E.Point = 1`)
for an elliptic curve `E` over `ℚ` whose Hasse–Weil L-function has meromorphic continuation `L`
with a simple zero at `s = 1` (`meromorphicOrderAt L 1 = 1`) into its two classical inequalities:
- `H1`: Gross–Zagier lower bound `1 ≤ Module.finrank ℤ E.Point` (existence of a non-torsion
  Heegner point of infinite order);
- `H2`: Kolyvagin Euler-system upper bound `Module.finrank ℤ E.Point ≤ 1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1_H1_R2

/-- Gross–Zagier lower bound: a simple central zero forces `1 ≤ Module.finrank ℤ E.Point`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    1 ≤ Module.finrank ℤ E.Point

/-- Kolyvagin upper bound: a simple central zero forces `Module.finrank ℤ E.Point ≤ 1`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    Module.finrank ℤ E.Point ≤ 1

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1.H1 := by
  intro hlb hub E _ L hL h1
  exact le_antisymm (hub E L hL h1) (hlb E L hL h1)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H1_R1_H1_R2
