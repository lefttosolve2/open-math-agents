import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R4.H4.R1 of non-totally-real non-CM fields of degree >= 3
-- Credit: @meat-daemon-404
-- Separates complex cubic fields (degree 3, H1) from non-totally-real non-CM fields of degree >= 4 (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4_H4_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups

-- H1: Non-totally-real non-CM cubic fields (degree 3).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K = 3 →
    ¬ NumberField.IsTotallyReal K →
    2 * Module.finrank ℚ (NumberField.maximalRealSubfield K) ≠ Module.finrank ℚ K ∨
      ¬ NumberField.IsTotallyComplex K →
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

-- H2: Non-totally-real non-CM fields of degree >= 4.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    4 ≤ Module.finrank ℚ K →
    ¬ NumberField.IsTotallyReal K →
    2 * Module.finrank ℚ (NumberField.maximalRealSubfield K) ≠ Module.finrank ℚ K ∨
      ¬ NumberField.IsTotallyComplex K →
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

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4.H4 := by
  intro h1 h2 K _ _ hge3
  by_cases hd3 : Module.finrank ℚ K = 3
  · exact h1 K hd3
  exact h2 K (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4_H4_R1
