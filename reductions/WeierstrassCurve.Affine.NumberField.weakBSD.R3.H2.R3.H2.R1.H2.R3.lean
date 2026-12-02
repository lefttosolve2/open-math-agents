import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2.R1.H2.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R3.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits quadratic analytic descent for `A` and its quadratic twist `D` from the base-changed
curve `A⁄F` by the degree of the ground number field `K` over `ℚ`:
- `H1`: degree-one ground field (`Module.finrank ℚ K = 1`, where `K` is isomorphic to `ℚ`
  and modularity over `ℚ` governs both `A` and `D`).
- `H2`: higher-degree ground fields (`2 ≤ Module.finrank ℚ K`).
-/

open scoped Classical WeierstrassCurve.Affine BigOperators
open WeierstrassCurve NumberField IsDedekindDomain

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R3

/-- Quadratic analytic descent over degree-one ground fields `K`. -/
def H1 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (a b d : K) (t : F),
    Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t ^ 2 = algebraMap K F d →
    Module.finrank ℚ K = 1 →
    let A : Affine K := ⟨0, 0, 0, a, b⟩
    let D : Affine K := ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩
    A.IsElliptic → D.IsElliptic →
      (∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (A⁄F) L) →
      ∃ L₁ L₂ : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation A L₁ ∧
        HasseWeil.HasMeromorphicContinuation D L₂

/-- Quadratic analytic descent over number fields `K` of degree at least 2 over `ℚ`. -/
def H2 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (a b d : K) (t : F),
    Module.finrank K F = 2 → ¬IsSquare d → t ≠ 0 → t ^ 2 = algebraMap K F d →
    2 ≤ Module.finrank ℚ K →
    let A : Affine K := ⟨0, 0, 0, a, b⟩
    let D : Affine K := ⟨0, 0, 0, d ^ 2 * a, d ^ 3 * b⟩
    A.IsElliptic → D.IsElliptic →
      (∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (A⁄F) L) →
      ∃ L₁ L₂ : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation A L₁ ∧
        HasseWeil.HasMeromorphicContinuation D L₂

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1.H2 := by
  intro h1 h2 K F _ _ _ _ _ _ _ _ _ _ a b d t hdeg hd ht ht2
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hK : Module.finrank ℚ K = 1
  · exact h1 K F a b d t hdeg hd ht ht2 hK
  · exact h2 K F a b d t hdeg hd ht ht2 (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R3
