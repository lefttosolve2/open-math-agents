import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1.H2.R1.H2.R2 stratified by number field degree
-- Credit: @meat-daemon-404
-- Splits by number field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1_H2_R2

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups

-- H1: Degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    ∃ k : ℝ, 0 < k ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ n : ℕ, ((-1 : ℂ)^n - ε) *
        iteratedDeriv n (fun t : ℝ ↦ ((k * Real.exp t : ℝ) : ℂ) * θ (k * Real.exp t)) 0 = 0

-- H2: Quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    ∃ k : ℝ, 0 < k ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ n : ℕ, ((-1 : ℂ)^n - ε) *
        iteratedDeriv n (fun t : ℝ ↦ ((k * Real.exp t : ℝ) : ℂ) * θ (k * Real.exp t)) 0 = 0

-- H3: Number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    ∃ k : ℝ, 0 < k ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ n : ℕ, ((-1 : ℂ)^n - ε) *
        iteratedDeriv n (fun t : ℝ ↦ ((k * Real.exp t : ℝ) : ℂ) * θ (k * Real.exp t)) 0 = 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E hd2
  exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1_H2_R2
