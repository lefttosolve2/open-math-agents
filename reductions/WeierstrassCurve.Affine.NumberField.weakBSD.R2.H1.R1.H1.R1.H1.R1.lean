import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H1.R1.H1.R1 of Gamma^d Mellin kernel W_d(t)
-- Credit: @meat-daemon-404
-- Separates the classical d = 1 exponential kernel W_1(t) = exp(-t) (H1) from higher-dimensional convolution kernels d >= 2 (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R1_H1_R1

open Complex Filter MeasureTheory Set Asymptotics
open scoped Topology BigOperators

def HasMellinKernelProps (d : ℕ) : Prop :=
  let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  ContinuousOn W (Ioi 0) ∧
    (∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, ∀ t : ℝ, 0 < t → |W t| ≤ C * t ^ (-R)) ∧
    ∀ s : ℂ, 0 < s.re → HasMellin (fun t : ℝ ↦ (W t : ℂ)) s (Gamma s ^ d)

-- H1: Base case d = 1 (classical exponential kernel with Mellin transform Gamma(s)).
def H1 : Prop := HasMellinKernelProps 1

-- H2: Higher-dimensional convolution kernels for all d >= 2 (Mellin transform Gamma(s)^d).
def H2 : Prop := ∀ d : ℕ, 2 ≤ d → HasMellinKernelProps d

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 d hd
  by_cases hd1 : d = 1
  · subst hd1; exact h1
  exact h2 d (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H1_R1_H1_R1
