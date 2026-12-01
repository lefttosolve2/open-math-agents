import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R3.H3.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R3.H3
-- Credit: @LiJiaHua1024

/-!
Reduces the bounded-exponent property for the 2-primary Tate-Shafarevich group of
elliptic curves `E` over `ℚ` without full rational 2-torsion to three disjoint
arithmetic regimes determined by rational 2-torsion and the integrality of `E.«j»`:
- `H1`: trivial rational 2-torsion and integral `j`-invariant (`E.«j».den = 1`),
  i.e., everywhere potentially good reduction with no rational 2-isogeny.
- `H2`: trivial rational 2-torsion and non-integral `j`-invariant (`E.«j».den ≠ 1`),
  i.e., at least one prime of potentially multiplicative reduction with no rational 2-isogeny.
- `H3`: exactly one nonidentity rational 2-torsion point, where a rational 2-isogeny exists.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R2

/-- Bounded 2-primary Sha exponent for elliptic curves over `ℚ` with trivial rational
2-torsion and integral `j`-invariant (`E.«j».den = 1`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den = 1 →
    ∃ e : ℕ, ∀ (x : E.tateShafarevich) (n : ℕ), (2 ^ n : ℕ) • x = 0 → (2 ^ e : ℕ) • x = 0

/-- Bounded 2-primary Sha exponent for elliptic curves over `ℚ` with trivial rational
2-torsion and non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    E.«j».den ≠ 1 →
    ∃ e : ℕ, ∀ (x : E.tateShafarevich) (n : ℕ), (2 ^ n : ℕ) • x = 0 → (2 ^ e : ℕ) • x = 0

/-- Bounded 2-primary Sha exponent for elliptic curves over `ℚ` with a unique
nonidentity rational 2-torsion point. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ x y : E.Point, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ (2 : ℕ) • x = 0 ∧ (2 : ℕ) • y = 0) →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ e : ℕ, ∀ (x : E.tateShafarevich) (n : ℕ), (2 ^ n : ℕ) • x = 0 → (2 ^ e : ℕ) • x = 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3.H3 := by
  intro h1 h2 h3 E _ hno2
  classical
  by_cases ht : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact h3 E hno2 ht
  · by_cases hj : E.«j».den = 1
    · exact h1 E ht hj
    · exact h2 E ht hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R2
