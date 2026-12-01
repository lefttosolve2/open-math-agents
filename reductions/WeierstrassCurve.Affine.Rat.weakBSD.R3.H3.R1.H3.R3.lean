import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R1.H3.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R1.H3
-- Credit: @LiJiaHua1024

/-! Split the Gross-Zagier and Kolyvagin single-modulus rank-1 descent bounds
(at a simple central zero `L 1 = 0`, `deriv L 1 ≠ 0`, existence of `m ≥ 2` with
`m * |E(ℚ)[m]| ≤ |E(ℚ) / m E(ℚ)| < m ^ 2 * |E(ℚ)[m]|`) into three arithmetic
regimes by rational 2-torsion and integrality of the `j`-invariant:
H1: curves with a nontrivial rational 2-torsion point (`∃ Q : E.Point, Q ≠ 0 ∧ 2 • Q = 0`),
    where 2-isogeny descent directly controls the 2-Selmer group;
H2: curves with trivial rational 2-torsion and integral `j`-invariant (`E.«j».den = 1`),
    covering potentially good reduction everywhere (including CM curves over `ℚ`);
H3: curves with trivial rational 2-torsion and non-integral `j`-invariant (`E.«j».den ≠ 1`),
    where potentially multiplicative reduction at some prime pairs with odd-prime
    Kolyvagin Euler-system descent. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H3_R3

/-- Single-modulus rank-1 descent bounds for curves with nontrivial rational 2-torsion. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L → L 1 = 0 → deriv L 1 ≠ 0 →
    (∃ Q : E.Point, Q ≠ 0 ∧ 2 • Q = 0) →
    ∃ m : ℕ, 2 ≤ m ∧
      m * Nat.card {P : E.Point // m • P = 0} ≤
        Nat.card (E.Point ⧸ (nsmulAddMonoidHom m : E.Point →+ E.Point).range) ∧
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom m : E.Point →+ E.Point).range) <
        m ^ 2 * Nat.card {P : E.Point // m • P = 0}

/-- Single-modulus rank-1 descent bounds for curves with trivial rational 2-torsion and integral `j`-invariant. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L → L 1 = 0 → deriv L 1 ≠ 0 →
    (¬ ∃ Q : E.Point, Q ≠ 0 ∧ 2 • Q = 0) →
    E.«j».den = 1 →
    ∃ m : ℕ, 2 ≤ m ∧
      m * Nat.card {P : E.Point // m • P = 0} ≤
        Nat.card (E.Point ⧸ (nsmulAddMonoidHom m : E.Point →+ E.Point).range) ∧
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom m : E.Point →+ E.Point).range) <
        m ^ 2 * Nat.card {P : E.Point // m • P = 0}

/-- Single-modulus rank-1 descent bounds for curves with trivial rational 2-torsion and non-integral `j`-invariant. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L → L 1 = 0 → deriv L 1 ≠ 0 →
    (¬ ∃ Q : E.Point, Q ≠ 0 ∧ 2 • Q = 0) →
    E.«j».den ≠ 1 →
    ∃ m : ℕ, 2 ≤ m ∧
      m * Nat.card {P : E.Point // m • P = 0} ≤
        Nat.card (E.Point ⧸ (nsmulAddMonoidHom m : E.Point →+ E.Point).range) ∧
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom m : E.Point →+ E.Point).range) <
        m ^ 2 * Nat.card {P : E.Point // m • P = 0}

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1.H3 := by
  intro h1 h2 h3 E _ L hL h0 hderiv
  classical
  by_cases h2t : ∃ Q : E.Point, Q ≠ 0 ∧ 2 • Q = 0
  · exact h1 E L hL h0 hderiv h2t
  · by_cases hj : E.«j».den = 1
    · exact h2 E L hL h0 hderiv h2t hj
    · exact h3 E L hL h0 hderiv h2t hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H3_R3
