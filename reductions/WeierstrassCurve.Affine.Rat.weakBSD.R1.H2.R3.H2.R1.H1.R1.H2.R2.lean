import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits finite 2-power character detection on order-two elements of the Tate-Shafarevich group
into three disjoint arithmetic regimes by base-field degree and j-invariant integrality:
- `H1`: rational base field (`Module.finrank ℚ K = 1`) and integral j-invariant (`E.«j».den = 1`).
- `H2`: rational base field (`Module.finrank ℚ K = 1`) and non-integral j-invariant (`E.«j».den ≠ 1`).
- `H3`: cubic base field (`Module.finrank ℚ K = 3`).
-/

open scoped Classical

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R1_H2_R2

/-- Finite 2-power character detection over degree-1 fields for curves with integral j-invariant. -/
def H1 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    Module.finrank ℚ K = 1 →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      E.«j».den = 1 →
      (∃ P : (E.baseChange K).Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
      ∀ x : (E.baseChange K).tateShafarevich, (2 : ℕ) • x = 0 → x ≠ 0 →
        ∃ k : ℕ, ∃ χ : (E.baseChange K).tateShafarevich →+ ZMod (2 ^ k), χ x ≠ 0

/-- Finite 2-power character detection over degree-1 fields for curves with non-integral j-invariant. -/
def H2 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    Module.finrank ℚ K = 1 →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      E.«j».den ≠ 1 →
      (∃ P : (E.baseChange K).Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
      ∀ x : (E.baseChange K).tateShafarevich, (2 : ℕ) • x = 0 → x ≠ 0 →
        ∃ k : ℕ, ∃ χ : (E.baseChange K).tateShafarevich →+ ZMod (2 ^ k), χ x ≠ 0

/-- Finite 2-power character detection over cubic fields (`Module.finrank ℚ K = 3`). -/
def H3 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    Module.finrank ℚ K = 3 →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      (∃ P : (E.baseChange K).Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
      ∀ x : (E.baseChange K).tateShafarevich, (2 : ℕ) • x = 0 → x ≠ 0 →
        ∃ k : ℕ, ∃ χ : (E.baseChange K).tateShafarevich →+ ZMod (2 ^ k), χ x ≠ 0

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 K _ hdeg E _ hP x hx2 hx0
  rcases hdeg with hdeg1 | hdeg3
  · by_cases hj : E.«j».den = 1
    · exact h1 K hdeg1 E hj hP x hx2 hx0
    · exact h2 K hdeg1 E hj hP x hx2 hx0
  · exact h3 K hdeg3 E hP x hx2 hx0

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R1_H2_R2
