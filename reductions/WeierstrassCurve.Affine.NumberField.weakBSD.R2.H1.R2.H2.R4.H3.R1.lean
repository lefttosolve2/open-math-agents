import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R4.H3.R1 of CM and higher totally real fields
-- Credit: @meat-daemon-404
-- Separates CM number fields (H1) from totally real number fields of degree >= 4 (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4_H3_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups

-- H1: Case of CM number fields (totally complex quadratic extensions of a totally real field).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    2 ≤ Module.finrank ℚ K →
    (NumberField.IsTotallyComplex K ∧
      2 * Module.finrank ℚ (NumberField.maximalRealSubfield K) = Module.finrank ℚ K) →
    ∀ (A B : 𝓞 K),
      let W : WeierstrassCurve K :=
        ⟨0, 0, 0, algebraMap (𝓞 K) K A, algebraMap (𝓞 K) K B⟩
      W.IsElliptic →
      let d := Module.finrank ℚ K
      let Ker := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
        Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
      let θ := fun x : ℝ ↦ ∑' n : ℕ, (W.LFunction n : ℂ) * (Ker (n * x) : ℂ)
      ∃ (k : ℕ) (b a : Fin k → ℂ) (c α : ℝ),
        (∀ j, -(3 / 2 : ℝ) ≤ (a j).re) ∧ 0 < c ∧ 0 < α ∧
        (fun x : ℝ ↦ θ x - ∑ j, b j * (x : ℂ) ^ a j)
          =O[𝓝[>] 0] (fun x ↦ Real.exp (-c * x ^ (-α)))

-- H2: Case of totally real number fields of degree >= 4.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    4 ≤ Module.finrank ℚ K → NumberField.IsTotallyReal K →
    ∀ (A B : 𝓞 K),
      let W : WeierstrassCurve K :=
        ⟨0, 0, 0, algebraMap (𝓞 K) K A, algebraMap (𝓞 K) K B⟩
      W.IsElliptic →
      let d := Module.finrank ℚ K
      let Ker := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
        Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
      let θ := fun x : ℝ ↦ ∑' n : ℕ, (W.LFunction n : ℂ) * (Ker (n * x) : ℂ)
      ∃ (k : ℕ) (b a : Fin k → ℂ) (c α : ℝ),
        (∀ j, -(3 / 2 : ℝ) ≤ (a j).re) ∧ 0 < c ∧ 0 < α ∧
        (fun x : ℝ ↦ θ x - ∑ j, b j * (x : ℂ) ^ a j)
          =O[𝓝[>] 0] (fun x ↦ Real.exp (-c * x ^ (-α)))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4.H3 := by
  intro h1 h2 K _ _ hge2 hdisj
  rcases hdisj with hcm | ⟨hge4, htr⟩
  · exact h1 K hge2 hcm
  · exact h2 K hge4 htr

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4_H3_R1
