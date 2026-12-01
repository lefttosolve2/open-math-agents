import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2.H2
-- Credit: @LiJiaHua1024

/-! Split the finiteness of the 2-primary Tate-Shafarevich subgroup
`{a : E.tateShafarevich // ∃ k : ℕ, 2 ^ k • a = 0}` outside analytic orders
0 and 1 into three arithmetic regimes by rational 2-torsion and integrality of
the `j`-invariant (`E.«j».den = 1`):
H1: curves with a nontrivial rational 2-torsion point, where 2-isogeny descent
    controls the 2-primary Selmer and Tate-Shafarevich layers;
H2: curves with no nontrivial rational 2-torsion and integral `j`-invariant
    (potentially good reduction everywhere);
H3: curves with no nontrivial rational 2-torsion and non-integral `j`-invariant
    (multiplicative reduction at some finite prime). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H2_R2

/-- Finiteness of the 2-primary Tate-Shafarevich subgroup outside analytic
orders 0 and 1 for elliptic curves with a nontrivial rational 2-torsion point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ 0 →
    meromorphicOrderAt L 1 ≠ 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    Finite {a : E.tateShafarevich // ∃ k : ℕ, 2 ^ k • a = 0}

/-- Finiteness of the 2-primary Tate-Shafarevich subgroup outside analytic
orders 0 and 1 for curves without rational 2-torsion and with integral
`j`-invariant. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ 0 →
    meromorphicOrderAt L 1 ≠ 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den = 1 →
    Finite {a : E.tateShafarevich // ∃ k : ℕ, 2 ^ k • a = 0}

/-- Finiteness of the 2-primary Tate-Shafarevich subgroup outside analytic
orders 0 and 1 for curves without rational 2-torsion and with non-integral
`j`-invariant. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ 0 →
    meromorphicOrderAt L 1 ≠ 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den ≠ 1 →
    Finite {a : E.tateShafarevich // ∃ k : ℕ, 2 ^ k • a = 0}

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3 E hE L hL h0 h1'
  classical
  by_cases htor : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact h1 E L hL h0 h1' htor
  · by_cases hj : E.«j».den = 1
    · exact h2 E L hL h0 h1' htor hj
    · exact h3 E L hL h0 h1' htor hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H2_R2
