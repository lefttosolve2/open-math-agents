import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H4.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H4
-- Credit: @LiJiaHua1024

/-!
Splits the Hecke L-function vanishing-order upper bound for weight-two cusp forms
of level `N` attached to `E / ℚ` into three disjoint level regimes at the wild
primes 2 and 3:
- `H1`: odd level (`¬ 2 ∣ N`), free of 2-adic wild ramification.
- `H2`: even level coprime to 3 (`2 ∣ N ∧ ¬ 3 ∣ N`).
- `H3`: level divisible by both 2 and 3 (`2 ∣ N ∧ 3 ∣ N`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R3

/-- Vanishing-order upper bound for matched weight-two cusp forms of odd level (`¬ 2 ∣ N`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ¬ 2 ∣ N →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∃ j : ℕ, j ≤ Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) ∧
      iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0

/-- Vanishing-order upper bound for matched weight-two cusp forms of even level coprime to 3 (`2 ∣ N ∧ ¬ 3 ∣ N`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    2 ∣ N → ¬ 3 ∣ N →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∃ j : ℕ, j ≤ Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) ∧
      iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0

/-- Vanishing-order upper bound for matched weight-two cusp forms of level divisible by 2 and 3 (`2 ∣ N ∧ 3 ∣ N`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    2 ∣ N → 3 ∣ N →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∃ j : ℕ, j ≤ Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) ∧
      iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2.H4 := by
  classical
  intro h1 h2 h3 E _ N _ f hmatch
  by_cases h2N : 2 ∣ N
  · by_cases h3N : 3 ∣ N
    · exact h3 E N f hmatch h2N h3N
    · exact h2 E N f hmatch h2N h3N
  · exact h1 E N f hmatch h2N

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R3
