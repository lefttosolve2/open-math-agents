import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the restriction-corestriction identity on Tate-Shafarevich groups for
odd-degree extensions `K / ℚ` of degree `1` or `3` into three disjoint regimes:
- `H1`: trivial extension degree `Module.finrank ℚ K = 1`.
- `H2`: cubic extensions `Module.finrank ℚ K = 3` for curves with integral
  `j`-invariant (`E.«j».den = 1`, everywhere potentially good reduction).
- `H3`: cubic extensions `Module.finrank ℚ K = 3` for curves with non-integral
  `j`-invariant (`E.«j».den ≠ 1`, potentially multiplicative reduction at some prime).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R2

/-- Restriction-corestriction transfer for degree-1 intermediate fields `K / ℚ`. -/
def H1 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    Module.finrank ℚ K = 1 →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ (res : E.tateShafarevich →+ (E.baseChange K).tateShafarevich)
        (cor : (E.baseChange K).tateShafarevich →+ E.tateShafarevich),
        ∀ x, cor (res x) = Module.finrank ℚ K • x

/-- Restriction-corestriction transfer for cubic extensions `K / ℚ` and curves with integral `j`-invariant (`E.«j».den = 1`). -/
def H2 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    Module.finrank ℚ K = 3 →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      E.«j».den = 1 →
      ∃ (res : E.tateShafarevich →+ (E.baseChange K).tateShafarevich)
        (cor : (E.baseChange K).tateShafarevich →+ E.tateShafarevich),
        ∀ x, cor (res x) = Module.finrank ℚ K • x

/-- Restriction-corestriction transfer for cubic extensions `K / ℚ` and curves with non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H3 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    Module.finrank ℚ K = 3 →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      E.«j».den ≠ 1 →
      ∃ (res : E.tateShafarevich →+ (E.baseChange K).tateShafarevich)
        (cor : (E.baseChange K).tateShafarevich →+ E.tateShafarevich),
        ∀ x, cor (res x) = Module.finrank ℚ K • x

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1.H2 := by
  classical
  intro h1 h2 h3 K _ hdeg E _
  rcases hdeg with hdeg1 | hdeg3
  · exact h1 K hdeg1 E
  · by_cases hj : E.«j».den = 1
    · exact h2 K hdeg3 E hj
    · exact h3 K hdeg3 E hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R2
