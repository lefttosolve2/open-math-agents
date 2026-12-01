import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H1
-- Credit: @LiJiaHua1024

/-! Split the higher-order 2-primary Selmer corank upper bound
`Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) ≤ a + 1` into three
arithmetic regimes by integrality of the `j`-invariant (`E.«j».den = 1`) and
existence of a nontrivial rational 2-torsion point:
H1: curves with integral `j`-invariant (potentially good reduction everywhere);
H2: curves with non-integral `j`-invariant (multiplicative reduction at some
    finite prime) and a nontrivial rational 2-torsion point;
H3: curves with non-integral `j`-invariant and no nontrivial rational
    2-torsion point. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R3

open WeierstrassCurve

/-- Higher-order 2-primary Selmer corank upper bound for curves with integral
`j`-invariant (potentially good reduction everywhere). -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    (¬ ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1)) →
    E.«j».den = 1 →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a ∧
      Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) ≤ a + 1

/-- Higher-order 2-primary Selmer corank upper bound for curves with
non-integral `j`-invariant and a nontrivial rational 2-torsion point. -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    (¬ ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1)) →
    E.«j».den ≠ 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a ∧
      Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) ≤ a + 1

/-- Higher-order 2-primary Selmer corank upper bound for curves with
non-integral `j`-invariant and no nontrivial rational 2-torsion point. -/
def H3 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    (¬ ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1)) →
    E.«j».den ≠ 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a ∧
      Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) ≤ a + 1

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3.H1 := by
  intro h1 h2 h3 E hE hhigh
  classical
  by_cases hj : E.«j».den = 1
  · exact h1 E hhigh hj
  · by_cases htor : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h2 E hhigh hj htor
    · exact h3 E hhigh hj htor

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H1_R3
