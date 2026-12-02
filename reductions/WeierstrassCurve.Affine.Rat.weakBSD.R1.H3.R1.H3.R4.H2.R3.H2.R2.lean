import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R3.H2.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R3.H2
-- Credit: @LiJiaHua1024

/-!
Splits the analytic rank 0 regime (`L(f, 1) ≠ 0`) into two separate arithmetic
obligations:
- `H1`: Kolyvagin rank-0 bound (`Module.finrank ℤ E.«Point» = 0`).
- `H2`: bounded `2`-primary torsion exponent in `Sha(E)` (`Sha(E)[2^(k+1)] = Sha(E)[2^k]`),
  which rules out nontrivial infinitely `2`-divisible `2`-torsion elements.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R2

/-- Analytic rank 0 implies Mordell-Weil rank 0 (Kolyvagin). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 →
    Module.finrank ℤ E.«Point» = 0

/-- Analytic rank 0 implies the `2`-primary torsion of `Sha(E)` has bounded exponent. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 →
    ∃ k : ℕ, ∀ z : E.tateShafarevich,
      (2 ^ (k + 1) : ℕ) • z = 0 → (2 ^ k : ℕ) • z = 0

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3.H2 := by
  intro hrank hexp E _ N _ f hc hL0
  refine ⟨hrank E N f hc hL0, fun x hx2 hdiv => ?_⟩
  obtain ⟨k, hk⟩ := hexp E N f hc hL0
  obtain ⟨y, hy⟩ := hdiv k
  have hyk1 : (2 ^ (k + 1) : ℕ) • y = 0 := by
    rw [pow_succ', mul_smul, hy, hx2]
  exact Eq.trans hy.symm (hk y hyk1)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R2
