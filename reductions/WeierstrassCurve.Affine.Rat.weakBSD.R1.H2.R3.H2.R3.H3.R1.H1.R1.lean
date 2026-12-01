import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R3.H3.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R3.H3.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the bounded-exponent claim for the 2-primary Tate-Shafarevich group
in the irreducible two-division cubic case by integrality of the `j`-invariant:
- `H1`: integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good reduction).
- `H2`: non-integral `j`-invariant (`E.«j».den ≠ 1`, potentially multiplicative reduction at some finite prime).
-/

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1_H1_R1

/-- Bounded 2-primary Tate-Shafarevich exponent in the irreducible cubic case with integral `j`-invariant (`E.«j».den = 1`). -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    Irreducible (X^3 + C (E.b₂/4)*X^2 + C (E.b₄/2)*X + C (E.b₆/4) : ℚ[X]) →
    E.«j».den = 1 →
    ∃ e : ℕ, ∀ (x : E.tateShafarevich) (n : ℕ), (2^n:ℕ) • x = 0 → (2^e:ℕ) • x = 0

/-- Bounded 2-primary Tate-Shafarevich exponent in the irreducible cubic case with non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    Irreducible (X^3 + C (E.b₂/4)*X^2 + C (E.b₄/2)*X + C (E.b₆/4) : ℚ[X]) →
    E.«j».den ≠ 1 →
    ∃ e : ℕ, ∀ (x : E.tateShafarevich) (n : ℕ), (2^n:ℕ) • x = 0 → (2^e:ℕ) • x = 0

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1.H1 := by
  intro hint hnonint E _ hirr
  by_cases hj : E.«j».den = 1
  · exact hint E hirr hj
  · exact hnonint E hirr hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1_H1_R1
