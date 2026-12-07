import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R4.H2.R1 of entire completed L-function for totally real degree 2 or 3
-- Credit: @meat-daemon-404
-- Separates real quadratic fields (degree 2, H1) from totally real cubic fields (degree 3, H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4_H2_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups

-- H1: Entire completed L-function over real quadratic fields (degree 2).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K = 2 →
    NumberField.IsTotallyReal K →
    ∀ (A B : 𝓞 K),
      let W : WeierstrassCurve K :=
        ⟨0, 0, 0, algebraMap (𝓞 K) K A, algebraMap (𝓞 K) K B⟩
      W.IsElliptic →
      let d := Module.finrank ℚ K
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        (∀ x : ℝ, 3 < x → F x = Complex.Gamma x ^ d * W.LSeries x) ∧
        ∀ α β : ℝ, ∃ C ≥ 0, ∀ z : ℂ, z.re ∈ Set.Icc α β → ‖F z‖ ≤ C / (1 + z.im ^ 2)

-- H2: Entire completed L-function over totally real cubic fields (degree 3).
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K = 3 →
    NumberField.IsTotallyReal K →
    ∀ (A B : 𝓞 K),
      let W : WeierstrassCurve K :=
        ⟨0, 0, 0, algebraMap (𝓞 K) K A, algebraMap (𝓞 K) K B⟩
      W.IsElliptic →
      let d := Module.finrank ℚ K
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        (∀ x : ℝ, 3 < x → F x = Complex.Gamma x ^ d * W.LSeries x) ∧
        ∀ α β : ℝ, ∃ C ≥ 0, ∀ z : ℂ, z.re ∈ Set.Icc α β → ‖F z‖ ≤ C / (1 + z.im ^ 2)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4.H2 := by
  intro h1 h2 K _ _ hge2 hle3
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h1 K hd2
  exact h2 K (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4_H2_R1
