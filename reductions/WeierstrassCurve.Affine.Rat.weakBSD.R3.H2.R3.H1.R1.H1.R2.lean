import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R3.H1.R1.H1.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R3.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the analytic rank 0 Kolyvagin finiteness conclusion (`Finite E.Point ∧ Finite E.tateShafarevich`)
into its two canonical arithmetic components for an elliptic curve `E` over `ℚ` whose Hasse–Weil
L-function has meromorphic continuation `L` with `meromorphicOrderAt L 1 = 0`:
- `H1`: finiteness of the Mordell–Weil group `E.Point` (algebraic rank 0);
- `H2`: finiteness of the Tate–Shafarevich group `E.tateShafarevich`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1_H1_R2

/-- Finiteness of the Mordell–Weil group `E.Point` when `L(E, s)` is nonvanishing at `s = 1`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    Finite E.Point

/-- Finiteness of the Tate–Shafarevich group `E.tateShafarevich` when `L(E, s)` is nonvanishing at
`s = 1`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    Finite E.tateShafarevich

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1.H1 := by
  intro hp hs E _ L hL h0
  exact ⟨hp E L hL h0, hs E L hL h0⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1_H1_R2
