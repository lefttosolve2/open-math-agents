import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H4.R2.H1.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H4.R2.H1
-- Credit: @LiJiaHua1024

/-!
Splits the two-primary Selmer parity comparison (Dokchitser-Dokchitser parity between analytic
order at `1` and corrected rank) into three disjoint conductor-level regimes according to
divisibility of the modular level `N` by the wild primes `2` and `3`:
- `H1`: even level (`2 ∣ N`), where wild `2`-adic local root numbers and Tamagawa factors enter;
- `H2`: odd level divisible by `3` (`¬ 2 ∣ N` and `3 ∣ N`), good at `2` with bad reduction at `3`;
- `H3`: level coprime to `6` (`¬ 2 ∣ N` and `¬ 3 ∣ N`), tame at both `2` and `3`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R2_H1_R1

/-- Two-primary Selmer parity comparison for modular parametrizations of even level `2 ∣ N`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N],
    2 ∣ N →
    ∀ (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
      let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
      let b := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
      ∃ a : ℕ, analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = a ∧
        a % 2 = b % 2

/-- Two-primary Selmer parity comparison for modular parametrizations of odd level divisible by
`3` (`¬ 2 ∣ N` and `3 ∣ N`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N],
    ¬ 2 ∣ N →
    3 ∣ N →
    ∀ (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
      let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
      let b := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
      ∃ a : ℕ, analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = a ∧
        a % 2 = b % 2

/-- Two-primary Selmer parity comparison for modular parametrizations of level coprime to `6`
(`¬ 2 ∣ N` and `¬ 3 ∣ N`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N],
    ¬ 2 ∣ N →
    ¬ 3 ∣ N →
    ∀ (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
      let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
      let b := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
      ∃ a : ℕ, analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = a ∧
        a % 2 = b % 2

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R2.H1 := by
  intro h2 h3 htame E _ N _
  by_cases hd2 : 2 ∣ N
  · exact h2 E N hd2
  · by_cases hd3 : 3 ∣ N
    · exact h3 E N hd2 hd3
    · exact htame E N hd2 hd3

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R2_H1_R1
