import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R3.H2.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R3.H2
-- Credit: @LiJiaHua1024

/-!
Reduces the existence of a dyadic level where locally soluble 2^n-torsion cocycles
grow strictly slower than (C * 2)^n for elliptic curves `E` over `ℚ` to three disjoint
arithmetic regimes determined by the integrality and 2-divisibility of the denominator
of `E.«j»`:
- `H1`: integral `j`-invariant (`E.«j».den = 1`), i.e., everywhere potentially good reduction.
- `H2`: non-integral `j`-invariant with even denominator (`E.«j».den ≠ 1` and `2 ∣ E.«j».den`),
  i.e., potentially multiplicative reduction at the prime `2`.
- `H3`: non-integral `j`-invariant with odd denominator (`E.«j».den ≠ 1` and `¬ 2 ∣ E.«j».den`),
  i.e., potentially multiplicative reduction only at odd primes.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3_H2_R3
open WeierstrassCurve ContinuousCohomology

/-- Sub-exponential dyadic cocycle growth for elliptic curves over `ℚ` with integral
`j`-invariant (`E.«j».den = 1`). -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    let X := E.galoisRepresentation
    let C := Nat.card {z : cocycles X 1 // π X 1 z = 0 ∧ (2 : ℕ) • z = 0}
    let S := fun n : ℕ =>
      Nat.card {z : cocycles X 1 // π X 1 z ∈ E.tateShafarevich ∧ (2 ^ n : ℕ) • z = 0}
    ∃ n : ℕ, S n < (C * 2) ^ n

/-- Sub-exponential dyadic cocycle growth for elliptic curves over `ℚ` with non-integral
`j`-invariant and even denominator (`E.«j».den ≠ 1`, `2 ∣ E.«j».den`). -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    2 ∣ E.«j».den →
    let X := E.galoisRepresentation
    let C := Nat.card {z : cocycles X 1 // π X 1 z = 0 ∧ (2 : ℕ) • z = 0}
    let S := fun n : ℕ =>
      Nat.card {z : cocycles X 1 // π X 1 z ∈ E.tateShafarevich ∧ (2 ^ n : ℕ) • z = 0}
    ∃ n : ℕ, S n < (C * 2) ^ n

/-- Sub-exponential dyadic cocycle growth for elliptic curves over `ℚ` with non-integral
`j`-invariant and odd denominator (`E.«j».den ≠ 1`, `¬ 2 ∣ E.«j».den`). -/
def H3 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    ¬ 2 ∣ E.«j».den →
    let X := E.galoisRepresentation
    let C := Nat.card {z : cocycles X 1 // π X 1 z = 0 ∧ (2 : ℕ) • z = 0}
    let S := fun n : ℕ =>
      Nat.card {z : cocycles X 1 // π X 1 z ∈ E.tateShafarevich ∧ (2 ^ n : ℕ) • z = 0}
    ∃ n : ℕ, S n < (C * 2) ^ n

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3.H2 := by
  intro h1 h2 h3 E _
  classical
  by_cases hj : E.«j».den = 1
  · exact h1 E hj
  · by_cases h2d : 2 ∣ E.«j».den
    · exact h2 E hj h2d
    · exact h3 E hj h2d

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3_H2_R3
