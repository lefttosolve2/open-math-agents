import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R1.H3.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R1.H3
-- Credit: @LiJiaHua1024

/-!
Splits the square-index property for the `2 ^ n`-liftable subgroup of `Sha(E)[2]`
(`|Sha(E)[2]| = t ^ 2 * |Sha(E)[2] ∩ 2 ^ n Sha(E)|`) into three disjoint regimes according to
the parity of the descent level `n` and integrality of `E.«j»`:
- `H1`: even descent levels (`n % 2 = 0`), where `2 ^ n` is an even power of `2`;
- `H2`: odd descent levels (`n % 2 = 1`) for curves with integral `j`-invariant (`E.«j».den = 1`),
  having everywhere potentially good reduction;
- `H3`: odd descent levels (`n % 2 = 1`) for curves with non-integral `j`-invariant
  (`E.«j».den ≠ 1`), having potentially multiplicative reduction at some prime dividing `E.«j».den`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1_H3_R2

/-- Square index of the `2 ^ n`-liftable subgroup of `Sha(E)[2]` at even descent levels
(`n % 2 = 0`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (n : ℕ),
    n % 2 = 0 →
    ∃ t : ℕ,
      Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0} = t ^ 2 *
        Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
          ∃ y : E.tateShafarevich, (2 ^ n : ℕ) • y = x}

/-- Square index of the `2 ^ n`-liftable subgroup of `Sha(E)[2]` at odd descent levels
(`n % 2 = 1`) for elliptic curves over `ℚ` with integral `j`-invariant (`E.«j».den = 1`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (n : ℕ),
    n % 2 = 1 →
    E.«j».den = 1 →
    ∃ t : ℕ,
      Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0} = t ^ 2 *
        Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
          ∃ y : E.tateShafarevich, (2 ^ n : ℕ) • y = x}

/-- Square index of the `2 ^ n`-liftable subgroup of `Sha(E)[2]` at odd descent levels
(`n % 2 = 1`) for elliptic curves over `ℚ` with non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (n : ℕ),
    n % 2 = 1 →
    E.«j».den ≠ 1 →
    ∃ t : ℕ,
      Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0} = t ^ 2 *
        Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
          ∃ y : E.tateShafarevich, (2 ^ n : ℕ) • y = x}

theorem main :
    H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1.H3 := by
  intro h1 h2 h3 E _ n
  classical
  by_cases hn : n % 2 = 0
  · exact h1 E n hn
  · have hn1 : n % 2 = 1 := by omega
    by_cases hj : E.«j».den = 1
    · exact h2 E n hn1 hj
    · exact h3 E n hn1 hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1_H3_R2
