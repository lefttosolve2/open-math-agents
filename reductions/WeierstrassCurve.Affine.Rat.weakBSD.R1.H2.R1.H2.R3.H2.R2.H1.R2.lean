import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H1
-- Credit: @LiJiaHua1024

/-!
Splits the absence of a 2-divisible tower in Sha for rational elliptic curves
with `j != 1728` into three disjoint arithmetic regimes by `j`-invariant:
- `H1`: the sextic-twist CM family (`E.«j» = 0`), where `Aut(E) = mu_6` and CM
  2-descent / Iwasawa theory apply.
- `H2`: curves with integral `j`-invariant outside `{0, 1728}`
  (`E.«j» ≠ 0`, `E.«j» ≠ 1728`, `E.«j».den = 1`), having everywhere potentially
  good reduction without extra automorphisms.
- `H3`: curves with non-integral `j`-invariant (`E.«j».den ≠ 1`), having
  potentially multiplicative reduction at some finite prime.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H1_R2

/-- Absence of a dyadic tower in Sha for the `j = 0` sextic-twist CM family. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.«j» = 0 →
    ¬ ∃ x : ℕ → E.tateShafarevich, x 0 ≠ 0 ∧ (2 : ℕ) • x 0 = 0 ∧
      ∀ n, (2 : ℕ) • x (n + 1) = x n

/-- Absence of a dyadic tower in Sha for curves with integral `j`-invariant outside `{0, 1728}`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j» ≠ 0 → E.«j» ≠ 1728 → E.«j».den = 1 →
    ¬ ∃ x : ℕ → E.tateShafarevich, x 0 ≠ 0 ∧ (2 : ℕ) • x 0 = 0 ∧
      ∀ n, (2 : ℕ) • x (n + 1) = x n

/-- Absence of a dyadic tower in Sha for curves with non-integral `j`-invariant. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.«j».den ≠ 1 →
    ¬ ∃ x : ℕ → E.tateShafarevich, x 0 ≠ 0 ∧ (2 : ℕ) • x 0 = 0 ∧
      ∀ n, (2 : ℕ) • x (n + 1) = x n

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2.H1 := by
  intro h1 h2 h3 E _ hj1728
  by_cases hj0 : E.«j» = 0
  · exact h1 E hj0
  · by_cases hden : E.«j».den = 1
    · exact h2 E hj0 hj1728 hden
    · exact h3 E hden

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H1_R2
