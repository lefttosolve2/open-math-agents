import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H2.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H2
-- Credit: @LiJiaHua1024

/-! Split squareness of the 3-torsion cardinality of Sha(E/K) by the arithmetic
type of the base number field K: degree 1 (rational base field), totally real
fields of degree at least 2, and non-totally-real fields of degree at least 2. -/

open NumberField

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R3

/-- Square order of the 3-torsion in Sha over number fields of degree 1. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    IsSquare (Nat.card {x : E.tateShafarevich // (3 : ℕ) • x = 0})

/-- Square order of the 3-torsion in Sha over totally real number fields of degree at least 2. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 ≤ Module.finrank ℚ K →
    IsTotallyReal K →
    IsSquare (Nat.card {x : E.tateShafarevich // (3 : ℕ) • x = 0})

/-- Square order of the 3-torsion in Sha over non-totally-real number fields of degree at least 2. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 ≤ Module.finrank ℚ K →
    ¬ IsTotallyReal K →
    IsSquare (Nat.card {x : E.tateShafarevich // (3 : ℕ) • x = 0})

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1.H2 := by
  intro hdeg1 hreal hnonreal K _ _ _ E _
  classical
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd : Module.finrank ℚ K = 1
  · exact hdeg1 K E hd
  · have h2 : 2 ≤ Module.finrank ℚ K := by omega
    by_cases hr : IsTotallyReal K
    · exact hreal K E h2 hr
    · exact hnonreal K E h2 hr

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R3
