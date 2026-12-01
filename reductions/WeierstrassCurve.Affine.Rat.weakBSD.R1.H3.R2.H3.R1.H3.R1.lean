import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R1.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R1.H3
-- Credit: @LiJiaHua1024

/-! Split the dyadic upper-bound estimate comparing the Hasse-Weil L-function
norm ratio `Q n = ‖L (1 + 2 * t n)‖ / ‖L (1 + t n)‖` against the finite-level
2-descent product growth `C (n + 1) / C n` into three arithmetic regimes:
H1: curves with integral `j`-invariant (`E.«j».den = 1`, i.e., potentially good
    reduction everywhere) that possess a nontrivial rational 2-torsion point;
H2: curves with integral `j`-invariant (`E.«j».den = 1`) and trivial rational
    2-torsion;
H3: curves with non-integral `j`-invariant (`E.«j».den ≠ 1`, i.e.,
    multiplicative reduction at some prime). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H3_R1

open Filter

/-- Dyadic upper bound for curves with integral `j`-invariant and rational 2-torsion. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
    E.«j».den = 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let C (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    let t (n : ℕ) := (((1 / 2 : ℝ) ^ n : ℝ) : ℂ)
    let Q (n : ℕ) := ‖L (1 + 2 * t n)‖ / ‖L (1 + t n)‖
    ∃ᶠ n in atTop, Q n ≤ 3 * ((C (n + 1) : ℝ) / (C n : ℝ))

/-- Dyadic upper bound for curves with integral `j`-invariant and trivial rational 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
    E.«j».den = 1 →
    ¬ (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    let C (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    let t (n : ℕ) := (((1 / 2 : ℝ) ^ n : ℝ) : ℂ)
    let Q (n : ℕ) := ‖L (1 + 2 * t n)‖ / ‖L (1 + t n)‖
    ∃ᶠ n in atTop, Q n ≤ 3 * ((C (n + 1) : ℝ) / (C n : ℝ))

/-- Dyadic upper bound for curves with non-integral `j`-invariant. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
    E.«j».den ≠ 1 →
    let C (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    let t (n : ℕ) := (((1 / 2 : ℝ) ^ n : ℝ) : ℂ)
    let Q (n : ℕ) := ‖L (1 + 2 * t n)‖ / ‖L (1 + t n)‖
    ∃ᶠ n in atTop, Q n ≤ 3 * ((C (n + 1) : ℝ) / (C n : ℝ))

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1.H3 := by
  classical
  intro h1 h2 h3 E hE L hL
  by_cases hj : E.«j».den = 1
  · by_cases ht : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h1 E L hL hj ht
    · exact h2 E L hL hj ht
  · exact h3 E L hL hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H3_R1
