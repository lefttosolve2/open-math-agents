import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H4_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H4.R1.H1.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H4.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits Kolyvagin finiteness of the Tate-Shafarevich group `E.tateShafarevich` for a modular
elliptic curve `E` over `ℚ` with modular form `f` into two disjoint analytic-rank regimes:
- `H1`: analytic rank `0`, where the central value `ModularForm.L (two_pos : (0 : ℤ) < 2) f 1` is
  nonzero;
- `H2`: analytic rank `1`, where the central value vanishes and the first derivative
  `deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1` is nonzero.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H4_R1_H1_R1

/-- Finiteness of `E.tateShafarevich` in the analytic rank `0` regime (`L(f, 1) ≠ 0`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 →
    Finite E.tateShafarevich

/-- Finiteness of `E.tateShafarevich` in the analytic rank `1` regime (`L(f, 1) = 0` and
`L'(f, 1) ≠ 0`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    Finite E.tateShafarevich

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H4_R1.H1 := by
  intro hr0 hr1 E _ N _ f hc ha
  classical
  by_cases h0 : ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0
  · rcases ha with hne | hd
    · exact absurd h0 hne
    · exact hr1 E N f hc h0 hd
  · exact hr0 E N f hc h0

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H4_R1_H1_R1
