import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R3.H3.R1 stratified by number field degree
-- Credit: @meat-daemon-404
-- Splits by number field degree: degree 1 (Q, H1), degree 2 (quadratic, H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R3_H3_R1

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
    let v := fun u : ℝ => Real.exp u * ∑' n, T n u
    let mass := ∫ t, v t^2
    let b := (∫ t, t*v t^2)/mass
    (Real.exp (2*b) * ∑' r : ℕ × ℕ,
      ((E.LFunction r.1 : ℝ) * (E.LFunction r.2 : ℝ)) *
      ∫ u, W (r.1 * Real.exp u) * W (r.2 * Real.exp (2*b-u)))^2 = mass^2

-- H2: Quadratic number fields (degree 2).
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    let W := fun t : ℝ => ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t*Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let T := fun (n : ℕ) (u : ℝ) => (E.LFunction n : ℝ) * W (n * Real.exp u)
    let v := fun u : ℝ => Real.exp u * ∑' n, T n u
    let mass := ∫ t, v t^2
    let b := (∫ t, t*v t^2)/mass
    (Real.exp (2*b) * ∑' r : ℕ × ℕ,
      ((E.LFunction r.1 : ℝ) * (E.LFunction r.2 : ℝ)) *
      ∫ u, W (r.1 * Real.exp u) * W (r.2 * Real.exp (2*b-u)))^2 = mass^2

-- H3: Number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    let W := fun t : ℝ => ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t*Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let T := fun (n : ℕ) (u : ℝ) => (E.LFunction n : ℝ) * W (n * Real.exp u)
    let v := fun u : ℝ => Real.exp u * ∑' n, T n u
    let mass := ∫ t, v t^2
    let b := (∫ t, t*v t^2)/mass
    (Real.exp (2*b) * ∑' r : ℕ × ℕ,
      ((E.LFunction r.1 : ℝ) * (E.LFunction r.2 : ℝ)) *
      ∫ u, W (r.1 * Real.exp u) * W (r.2 * Real.exp (2*b-u)))^2 = mass^2

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R3.H3 := by
  intro h1 h2 h3 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E hd2
  exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R3_H3_R1
