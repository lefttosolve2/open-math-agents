import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R3.H3.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R3.H3
-- Credit: @LiJiaHua1024

/-!
Splits the analytic rank 1 regime (`L(f, 1) = 0`, `L'(f, 1) ≠ 0`) into three
classical arithmetic obligations:
- `H1`: Gross-Zagier lower bound (`1 ≤ Module.finrank ℤ E.«Point»`).
- `H2`: Kolyvagin upper bound (`Module.finrank ℤ E.«Point» ≤ 1`).
- `H3`: bounded `2`-primary torsion exponent in `Sha(E)` (`Sha(E)[2^(k+1)] = Sha(E)[2^k]`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R2

/-- Gross-Zagier lower bound: a simple zero at `s = 1` forces Mordell-Weil rank at least `1`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    1 ≤ Module.finrank ℤ E.«Point»

/-- Kolyvagin upper bound: a simple zero at `s = 1` forces Mordell-Weil rank at most `1`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    Module.finrank ℤ E.«Point» ≤ 1

/-- Analytic rank 1 implies the `2`-primary torsion of `Sha(E)` has bounded exponent. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    ∃ k : ℕ, ∀ z : E.tateShafarevich,
      (2 ^ (k + 1) : ℕ) • z = 0 → (2 ^ k : ℕ) • z = 0

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3.H3 := by
  intro hlo hhi hexp E _ N _ f hc hL0 hL1
  refine ⟨Nat.le_antisymm (hhi E N f hc hL0 hL1) (hlo E N f hc hL0 hL1), fun x hx2 hdiv => ?_⟩
  obtain ⟨k, hk⟩ := hexp E N f hc hL0 hL1
  obtain ⟨y, hy⟩ := hdiv k
  have hyk1 : (2 ^ (k + 1) : ℕ) • y = 0 := by
    rw [pow_succ', mul_smul, hy, hx2]
  exact Eq.trans hy.symm (hk y hyk1)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R2
