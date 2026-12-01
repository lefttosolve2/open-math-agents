import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H2.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R3.H2
-- Credit: @LiJiaHua1024

/-!
Splits the 2-primary Selmer parity theorem (Dokchitser-Dokchitser) for elliptic curves `E` over `ℚ`
into three disjoint arithmetic classes according to rational 2-torsion and integrality of `E.«j»`:
- `H1`: curves with a nontrivial rational 2-torsion point
  (`∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0`), where 2-isogeny descent applies directly;
- `H2`: curves with trivial rational 2-torsion and integral `j`-invariant (`E.«j».den = 1`),
  having everywhere potentially good reduction;
- `H3`: curves with trivial rational 2-torsion and non-integral `j`-invariant (`E.«j».den ≠ 1`),
  having potentially multiplicative reduction at primes dividing `E.«j».den`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H2_R2

/-- The 2-primary Selmer parity theorem for elliptic curves over `ℚ` with a nontrivial rational
2-torsion point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) % 2 = a % 2

/-- The 2-primary Selmer parity theorem for elliptic curves over `ℚ` with trivial rational
2-torsion and integral `j`-invariant (`E.«j».den = 1`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den = 1 →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) % 2 = a % 2

/-- The 2-primary Selmer parity theorem for elliptic curves over `ℚ` with trivial rational
2-torsion and non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den ≠ 1 →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) % 2 = a % 2

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3.H2 := by
  intro h2tor hint hnonint E _ L a hL ha
  classical
  by_cases ht : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact h2tor E L a hL ha ht
  · by_cases hj : E.«j».den = 1
    · exact hint E L a hL ha ht hj
    · exact hnonint E L a hL ha ht hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3_H2_R2
