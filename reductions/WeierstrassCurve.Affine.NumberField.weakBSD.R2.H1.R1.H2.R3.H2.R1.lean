import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R3.H2.R1 stratified by number field degree
-- Credit: @meat-daemon-404
-- Splits by number field degree: degree 1 (Q, H1), degree 2 (quadratic, H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R3_H2_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups

-- H1: Degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    let W := fun t : ℝ => ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t*Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let T := fun (n : ℕ) (u : ℝ) => (E.LFunction n : ℝ) * W (n * Real.exp u)
    (∀ u, Summable (fun n => T n u)) ∧ ∀ b : ℝ,
      (∀ r : ℕ × ℕ, Integrable (fun u => T r.1 u * T r.2 (2*b-u))) ∧
      Summable (fun r : ℕ × ℕ => ∫ u, ‖T r.1 u * T r.2 (2*b-u)‖)

-- H2: Quadratic number fields (degree 2).
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    let W := fun t : ℝ => ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t*Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let T := fun (n : ℕ) (u : ℝ) => (E.LFunction n : ℝ) * W (n * Real.exp u)
    (∀ u, Summable (fun n => T n u)) ∧ ∀ b : ℝ,
      (∀ r : ℕ × ℕ, Integrable (fun u => T r.1 u * T r.2 (2*b-u))) ∧
      Summable (fun r : ℕ × ℕ => ∫ u, ‖T r.1 u * T r.2 (2*b-u)‖)

-- H3: Number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    let W := fun t : ℝ => ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t*Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let T := fun (n : ℕ) (u : ℝ) => (E.LFunction n : ℝ) * W (n * Real.exp u)
    (∀ u, Summable (fun n => T n u)) ∧ ∀ b : ℝ,
      (∀ r : ℕ × ℕ, Integrable (fun u => T r.1 u * T r.2 (2*b-u))) ∧
      Summable (fun r : ℕ × ℕ => ∫ u, ‖T r.1 u * T r.2 (2*b-u)‖)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R3.H2 := by
  intro h1 h2 h3 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E hd2
  exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R3_H2_R1
