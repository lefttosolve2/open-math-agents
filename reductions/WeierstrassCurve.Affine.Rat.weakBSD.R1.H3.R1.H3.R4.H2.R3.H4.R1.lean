import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R3.H4.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R3.H4
-- Credit: @LiJiaHua1024

/-!
Splits the higher-rank 2-Selmer rank equality for modular elliptic curves `E / ℚ`
of analytic rank `a ≥ 2` into three disjoint arithmetic regimes:
- `H1`: exact analytic rank `a = 2`, the minimal higher-rank threshold.
- `H2`: analytic rank `a ≥ 3` with integral `j`-invariant (`E.«j».den = 1`,
  everywhere potentially good reduction).
- `H3`: analytic rank `a ≥ 3` with non-integral `j`-invariant (`E.«j».den ≠ 1`,
  potentially multiplicative reduction at some finite prime).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H4_R1

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1

/-- Higher-rank 2-Selmer rank equality at the minimal threshold `a = 2`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2)
    (a : ℕ),
    a = 2 →
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
    iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    Module.finrank ℤ E.Point + Nat.«log» 2 (Nat.card V) = a

/-- Higher-rank 2-Selmer rank equality for `a ≥ 3` and integral `j`-invariant. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2)
    (a : ℕ),
    3 ≤ a →
    E.«j».den = 1 →
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
    iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    Module.finrank ℤ E.Point + Nat.«log» 2 (Nat.card V) = a

/-- Higher-rank 2-Selmer rank equality for `a ≥ 3` and non-integral `j`-invariant. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2)
    (a : ℕ),
    3 ≤ a →
    E.«j».den ≠ 1 →
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
    iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    Module.finrank ℤ E.Point + Nat.«log» 2 (Nat.card V) = a

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3.H4 := by
  intro h1 h2 h3 E _ N _ f a ha hq hzero hne
  by_cases ha2 : a = 2
  · exact h1 E N f a ha2 hq hzero hne
  · have ha3 : 3 ≤ a := by omega
    by_cases hj : E.«j».den = 1
    · exact h2 E N f a ha3 hj hq hzero hne
    · exact h3 E N f a ha3 hj hq hzero hne

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H4_R1
