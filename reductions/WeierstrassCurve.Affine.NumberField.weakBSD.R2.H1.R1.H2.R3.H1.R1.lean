import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R3.H1.R1 of L^2 regularity and first moment of profile v
-- Credit: @meat-daemon-404
-- Splits continuity and L^2/weighted integrability of v by field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R3_H1_R1

open MeasureTheory
open scoped BigOperators

def HasRegularL2Profile (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] : Prop :=
  let W := fun t : ℝ => ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  let T := fun (n : ℕ) (u : ℝ) => (E.LFunction n : ℝ) * W (n * Real.exp u)
  let v := fun u : ℝ => Real.exp u * ∑' n, T n u
  Continuous v ∧ Integrable (fun t => v t ^ 2) ∧ Integrable (fun t => t * v t ^ 2)

-- H1: Continuity and L^2 moment integrability of v over degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 → HasRegularL2Profile K E

-- H2: Continuity and L^2 moment integrability of v over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 → HasRegularL2Profile K E

-- H3: Continuity and L^2 moment integrability of v over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K → HasRegularL2Profile K E

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R3.H1 := by
  intro h1 h2 h3 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E hd2
  exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R3_H1_R1
