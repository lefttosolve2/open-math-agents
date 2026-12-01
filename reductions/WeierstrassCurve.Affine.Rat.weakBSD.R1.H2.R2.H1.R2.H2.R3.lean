import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R2.H2.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R2.H2
-- Credit: @LiJiaHua1024

/-!
Reduces the existence of a biadditive `AddCircle (1 : ℚ)`-valued pairing detecting every nonzero
2-torsion element of `E.tateShafarevich` to three disjoint arithmetic regimes determined by
rational 2-torsion and integrality of `E.«j»`:
- `H1`: 2-isogeny regime — curves with a nontrivial rational 2-torsion point.
- `H2`: curves with trivial rational 2-torsion and integral `j`-invariant (`E.«j».den = 1`).
- `H3`: curves with trivial rational 2-torsion and non-integral `j`-invariant (`E.«j».den ≠ 1`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2_H2_R3

/-- Cassels-Tate 2-torsion detection pairing for elliptic curves over `ℚ`
with a nontrivial rational 2-torsion point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ b : E.tateShafarevich →+ E.tateShafarevich →+ AddCircle (1 : ℚ),
      ∀ x : E.tateShafarevich, (2 : ℕ) • x = 0 → x ≠ 0 → ∃ y, b x y ≠ 0

/-- Cassels-Tate 2-torsion detection pairing for elliptic curves over `ℚ`
with trivial rational 2-torsion and integral `j`-invariant (`E.«j».den = 1`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den = 1 →
    ∃ b : E.tateShafarevich →+ E.tateShafarevich →+ AddCircle (1 : ℚ),
      ∀ x : E.tateShafarevich, (2 : ℕ) • x = 0 → x ≠ 0 → ∃ y, b x y ≠ 0

/-- Cassels-Tate 2-torsion detection pairing for elliptic curves over `ℚ`
with trivial rational 2-torsion and non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den ≠ 1 →
    ∃ b : E.tateShafarevich →+ E.tateShafarevich →+ AddCircle (1 : ℚ),
      ∀ x : E.tateShafarevich, (2 : ℕ) • x = 0 → x ≠ 0 → ∃ y, b x y ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2.H2 := by
  intro h1 h2 h3 E _
  classical
  by_cases ht : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact h1 E ht
  · by_cases hj : E.«j».den = 1
    · exact h2 E ht hj
    · exact h3 E ht hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2_H2_R3
