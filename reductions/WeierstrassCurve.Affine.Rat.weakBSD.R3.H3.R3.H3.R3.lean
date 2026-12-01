import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R3.H3.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R3.H3
-- Credit: @LiJiaHua1024

/-! Split the analytic-rank-0 torsion implication for elliptic curves `E` over `ℚ`
(if `meromorphicOrderAt L 1 = 0` then every rational point `P : E.Point` is torsion)
into three arithmetic regimes by integrality of the `j`-invariant and existence of
nontrivial rational 2-torsion:
H1: integral `j`-invariant (`E.«j».den = 1`), covering all curves with potentially
    good reduction everywhere (including every CM elliptic curve over `ℚ`, where
    Coates-Wiles and Rubin yield finiteness of `E(ℚ)` when `L(E, 1) ≠ 0`);
H2: non-integral `j`-invariant (`E.«j».den ≠ 1`) with a nontrivial rational
    2-torsion point (`∃ Q : E.Point, Q ≠ 0 ∧ 2 • Q = 0`), where 2-isogeny descent
    and Kolyvagin's Euler system bound the 2-primary Selmer group;
H3: non-integral `j`-invariant (`E.«j».den ≠ 1`) with trivial rational 2-torsion
    (`¬ ∃ Q : E.Point, Q ≠ 0 ∧ 2 • Q = 0`), where odd-prime Kolyvagin/Kato Euler
    systems force every rational point to have finite order. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H3_R3

/-- Analytic rank 0 implies every rational point is torsion for curves with integral `j`-invariant. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    E.«j».den = 1 →
    ∀ P : E.Point, ∃ n : ℕ, n ≠ 0 ∧ n • P = 0

/-- Analytic rank 0 implies every rational point is torsion for curves with non-integral `j`-invariant and rational 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    E.«j».den ≠ 1 →
    (∃ Q : E.Point, Q ≠ 0 ∧ 2 • Q = 0) →
    ∀ P : E.Point, ∃ n : ℕ, n ≠ 0 ∧ n • P = 0

/-- Analytic rank 0 implies every rational point is torsion for curves with non-integral `j`-invariant and trivial rational 2-torsion. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    E.«j».den ≠ 1 →
    (¬ ∃ Q : E.Point, Q ≠ 0 ∧ 2 • Q = 0) →
    ∀ P : E.Point, ∃ n : ℕ, n ≠ 0 ∧ n • P = 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3.H3 := by
  intro h1 h2 h3 E _ L hL hord P
  classical
  by_cases hj : E.«j».den = 1
  · exact h1 E L hL hord hj P
  · by_cases h2t : ∃ Q : E.Point, Q ≠ 0 ∧ 2 • Q = 0
    · exact h2 E L hL hord hj h2t P
    · exact h3 E L hL hord hj h2t P

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H3_R3
