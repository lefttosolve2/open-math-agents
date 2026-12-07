import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2.R2 of quadratic base-change rank inequality
-- Credit: @meat-daemon-404
-- Splits the quadratic base-change rank inequality into base field degree 1 (K ~= Q, H1) and base field degree >= 2 (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R2

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups

-- H1: Quadratic base-change rank inequality when base field K has degree 1 (Q).
def H1 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (a b d : K) (t : F) (v : VariableChange F),
    Module.finrank ℚ K = 1 →
    Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t^2 = algebraMap K F d →
    let A : Affine K := ⟨0,0,0,a,b⟩
    let D : Affine K := ⟨0,0,0,d^2*a,d^3*b⟩
    A.IsElliptic → D.IsElliptic → ∀ L : ℂ → ℂ,
      HasseWeil.HasMeromorphicContinuation (v • (A⁄F)) L →
      ∃ (L₁ L₂ : ℂ → ℂ) (S T : Finset ℕ) (c e : ℕ → ℤ),
        let P := fun z : ℂ ↦ ∑ n ∈ S, (c n : ℂ) * Complex.exp (-z * (Real.log ((n:ℝ)+1) : ℂ))
        let Q := fun z : ℂ ↦ ∑ n ∈ T, (e n : ℂ) * Complex.exp (-z * (Real.log ((n:ℝ)+1) : ℂ))
        HasseWeil.HasMeromorphicContinuation A L₁ ∧
        HasseWeil.HasMeromorphicContinuation D L₂ ∧ P 1 ≠ 0 ∧ Q 1 ≠ 0 ∧
        ∀ z : ℂ, 3/2 < z.re →
          P z * (v • (A⁄F)).LSeries z = Q z * (A.LSeries z * D.LSeries z)

-- H2: Quadratic base-change rank inequality when base field K has degree >= 2.
def H2 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (a b d : K) (t : F) (v : VariableChange F),
    2 ≤ Module.finrank ℚ K →
    Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t^2 = algebraMap K F d →
    let A : Affine K := ⟨0,0,0,a,b⟩
    let D : Affine K := ⟨0,0,0,d^2*a,d^3*b⟩
    A.IsElliptic → D.IsElliptic → ∀ L : ℂ → ℂ,
      HasseWeil.HasMeromorphicContinuation (v • (A⁄F)) L →
      ∃ (L₁ L₂ : ℂ → ℂ) (S T : Finset ℕ) (c e : ℕ → ℤ),
        let P := fun z : ℂ ↦ ∑ n ∈ S, (c n : ℂ) * Complex.exp (-z * (Real.log ((n:ℝ)+1) : ℂ))
        let Q := fun z : ℂ ↦ ∑ n ∈ T, (e n : ℂ) * Complex.exp (-z * (Real.log ((n:ℝ)+1) : ℂ))
        HasseWeil.HasMeromorphicContinuation A L₁ ∧
        HasseWeil.HasMeromorphicContinuation D L₂ ∧ P 1 ≠ 0 ∧ Q 1 ≠ 0 ∧
        ∀ z : ℂ, 3/2 < z.re →
          P z * (v • (A⁄F)).LSeries z = Q z * (A.LSeries z * D.LSeries z)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3.H2 := by
  intro h1 h2 K F _ _ _ _ _ _ _ _ _ _ a b d t v
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K F a b d t v hd1
  exact h2 K F a b d t v (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R2
