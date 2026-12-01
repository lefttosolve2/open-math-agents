import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R1.H3.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R1.H3
-- Credit: @LiJiaHua1024

/-! Split the finiteness of the 2-primary Tate-Shafarevich subgroup of an
elliptic curve `E` over `ℚ` with analytic rank not in `{0, 1}` into three
arithmetic regimes by rational 2-torsion and integrality of the `j`-invariant:
H1: curves with a nontrivial rational 2-torsion point
    (`∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0`, where 2-isogeny descent applies);
H2: curves with trivial rational 2-torsion and integral `j`-invariant
    (`E.«j».den = 1`, potentially good reduction everywhere);
H3: curves with trivial rational 2-torsion and non-integral `j`-invariant
    (`E.«j».den ≠ 1`, multiplicative reduction at some prime). -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1_H3_R2

/-- Finiteness of the 2-primary Tate-Shafarevich subgroup for higher-rank curves
with a nontrivial rational 2-torsion point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ 0 →
    meromorphicOrderAt L 1 ≠ 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    Finite {x : E.tateShafarevich // ∃ k : ℕ, 2 ^ k • x = 0}

/-- Finiteness of the 2-primary Tate-Shafarevich subgroup for higher-rank curves
with trivial rational 2-torsion and integral `j`-invariant. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ 0 →
    meromorphicOrderAt L 1 ≠ 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den = 1 →
    Finite {x : E.tateShafarevich // ∃ k : ℕ, 2 ^ k • x = 0}

/-- Finiteness of the 2-primary Tate-Shafarevich subgroup for higher-rank curves
with trivial rational 2-torsion and non-integral `j`-invariant. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ 0 →
    meromorphicOrderAt L 1 ≠ 1 →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den ≠ 1 →
    Finite {x : E.tateShafarevich // ∃ k : ℕ, 2 ^ k • x = 0}

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1.H3 := by
  intro h1 h2 h3 E _ L hL h0 h1ord
  classical
  by_cases h2tor : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact h1 E L hL h0 h1ord h2tor
  · by_cases hj : E.«j».den = 1
    · exact h2 E L hL h0 h1ord h2tor hj
    · exact h3 E L hL h0 h1ord h2tor hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1_H3_R2
