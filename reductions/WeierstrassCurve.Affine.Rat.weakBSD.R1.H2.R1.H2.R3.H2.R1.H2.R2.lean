import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R1.H2.R2 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the squareness of the `2`-torsion cardinality of the Tate–Shafarevich group
(`∃ r > 0, |Sha(E)[2]| = r ^ 2`) for non-exceptional elliptic curves `E` over `ℚ` into three
disjoint arithmetic classes determined by rational `2`-torsion and integrality of `E.«j»`:
- `H1`: curves with a nontrivial rational `2`-torsion point (`∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0`),
  where `2`-isogeny descent applies directly;
- `H2`: curves with trivial rational `2`-torsion and integral `j`-invariant (`E.«j».den = 1`),
  having everywhere potentially good reduction;
- `H3`: curves with trivial rational `2`-torsion and non-integral `j`-invariant (`E.«j».den ≠ 1`),
  having potentially multiplicative reduction at some prime dividing `E.«j».den`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1_H2_R2

/-- Squareness of `|Sha(E)[2]|` for non-exceptional elliptic curves over `ℚ` possessing a
nontrivial rational `2`-torsion point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∀ p : ℕ, p.Prime → p % 8 = 3 → ∀ v : WeierstrassCurve.VariableChange ℚ,
      E ≠ v • (⟨0, 0, 0, -(p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ) ∧
      E ≠ v • (⟨0, 0, 0, 4 * (p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ)) →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ r : ℕ, 0 < r ∧ Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0} = r ^ 2

/-- Squareness of `|Sha(E)[2]|` for non-exceptional elliptic curves over `ℚ` with trivial
rational `2`-torsion and integral `j`-invariant (`E.«j».den = 1`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∀ p : ℕ, p.Prime → p % 8 = 3 → ∀ v : WeierstrassCurve.VariableChange ℚ,
      E ≠ v • (⟨0, 0, 0, -(p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ) ∧
      E ≠ v • (⟨0, 0, 0, 4 * (p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ)) →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den = 1 →
    ∃ r : ℕ, 0 < r ∧ Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0} = r ^ 2

/-- Squareness of `|Sha(E)[2]|` for non-exceptional elliptic curves over `ℚ` with trivial
rational `2`-torsion and non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∀ p : ℕ, p.Prime → p % 8 = 3 → ∀ v : WeierstrassCurve.VariableChange ℚ,
      E ≠ v • (⟨0, 0, 0, -(p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ) ∧
      E ≠ v • (⟨0, 0, 0, 4 * (p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ)) →
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den ≠ 1 →
    ∃ r : ℕ, 0 < r ∧ Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0} = r ^ 2

theorem main :
    H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2 h3 E _ hcurve
  classical
  by_cases htors : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact h1 E hcurve htors
  · by_cases hj : E.«j».den = 1
    · exact h2 E hcurve htors hj
    · exact h3 E hcurve htors hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1_H2_R2
