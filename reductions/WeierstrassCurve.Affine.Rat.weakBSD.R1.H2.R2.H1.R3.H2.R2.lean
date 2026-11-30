import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R3.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R3.H2
-- Credit: @LiJiaHua1024

/-! Split the dyadic cocycle growth bound for elliptic curves over `ℚ` by
integrality of the j-invariant:
- `H1`: integral j-invariant (`E.«j».den = 1`), covering all curves with
  everywhere potentially good reduction (including all rational CM curves);
- `H2`: non-integral j-invariant (`2 ≤ E.«j».den`), covering strictly non-CM
  curves with potential multiplicative reduction at primes dividing `E.«j».den`. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3_H2_R2
open WeierstrassCurve ContinuousCohomology

/-- Dyadic cocycle growth bound for rational elliptic curves with integral j-invariant. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    let X := E.galoisRepresentation
    let C := Nat.card {z : cocycles X 1 // π X 1 z = 0 ∧ (2 : ℕ) • z = 0}
    let S := fun n : ℕ => Nat.card {z : cocycles X 1 // π X 1 z ∈ E.tateShafarevich ∧ (2 ^ n : ℕ) • z = 0}
    ∃ n : ℕ, S n < (C * 2) ^ n

/-- Dyadic cocycle growth bound for rational elliptic curves with non-integral j-invariant. -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    2 ≤ E.«j».den →
    let X := E.galoisRepresentation
    let C := Nat.card {z : cocycles X 1 // π X 1 z = 0 ∧ (2 : ℕ) • z = 0}
    let S := fun n : ℕ => Nat.card {z : cocycles X 1 // π X 1 z ∈ E.tateShafarevich ∧ (2 ^ n : ℕ) • z = 0}
    ∃ n : ℕ, S n < (C * 2) ^ n

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3.H2 := by
  intro h1 h2 E _
  have hpos : 0 < E.«j».den := E.«j».den_pos
  by_cases hj : E.«j».den = 1
  · exact h1 E hj
  · exact h2 E (by omega)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3_H2_R2
