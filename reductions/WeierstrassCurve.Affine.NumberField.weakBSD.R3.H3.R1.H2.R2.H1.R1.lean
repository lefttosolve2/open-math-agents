import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1.H2.R2.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1.H2.R2.H1
-- Credit: @LiJiaHua1024

/-!
Splits the analytic rank-1 nontorsion rational point problem over number fields by extension
degree over the rationals:
- `H1`: Degree-1 base fields (`Module.finrank ℚ K = 1`, the classical rational Gross-Zagier
  and Kolyvagin regime).
- `H2`: Higher-degree number fields (`2 ≤ Module.finrank ℚ K`).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R2_H1_R1

/-- Analytic rank one over degree-1 number fields supplies a nontorsion rational point. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = (1 : WithTop ℤ) →
    Module.finrank ℚ K = 1 →
      ∃ P : E.«Point», ∀ m : ℤ, m ≠ 0 → m • P ≠ 0

/-- Analytic rank one over number fields of degree at least 2 supplies a nontorsion point. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = (1 : WithTop ℤ) →
    2 ≤ Module.finrank ℚ K →
      ∃ P : E.«Point», ∀ m : ℤ, m ≠ 0 → m • P ≠ 0

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R2.H1 := by
  intro h1 h2 K _ _ _ E _ L hL hord
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases h1deg : Module.finrank ℚ K = 1
  · exact h1 K E L hL hord h1deg
  · exact h2 K E L hL hord (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R2_H1_R1
