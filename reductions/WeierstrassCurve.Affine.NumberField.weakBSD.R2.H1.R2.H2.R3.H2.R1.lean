import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R3.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R3.H2
-- Credit: @LiJiaHua1024

/-!
Splits entire continuation and uniform vertical-strip decay of the completed L-function
`Gamma(s)^d * L(E/K, s)` by the degree `d = [K : Q]` of the base number field:
- `H1`: degree at most 1 (rational base field `K = Q`, the classical modularity regime).
- `H2`: degree 2 (quadratic number fields).
- `H3`: degree at least 3 (higher-degree number fields).
-/

open Complex Set

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R3_H2_R1

/-- Entire continuation and vertical-strip decay over degree-1 number fields (`[K : Q] <= 1`). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K ≤ 1 →
    let d := Module.finrank ℚ K
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, (d : ℝ) + 6 ≤ s.«re» → F s = Gamma s ^ d * E.LSeries s) ∧
      ∀ a b : ℝ, ∃ C ≥ 0, ∀ z : ℂ, z.«re» ∈ Icc a b → ‖F z‖ ≤ C / (1 + z.«im» ^ 2)

/-- Entire continuation and vertical-strip decay over quadratic number fields (`[K : Q] = 2`). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    let d := Module.finrank ℚ K
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, (d : ℝ) + 6 ≤ s.«re» → F s = Gamma s ^ d * E.LSeries s) ∧
      ∀ a b : ℝ, ∃ C ≥ 0, ∀ z : ℂ, z.«re» ∈ Icc a b → ‖F z‖ ≤ C / (1 + z.«im» ^ 2)

/-- Entire continuation and vertical-strip decay over number fields of degree at least 3. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    let d := Module.finrank ℚ K
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, (d : ℝ) + 6 ≤ s.«re» → F s = Gamma s ^ d * E.LSeries s) ∧
      ∀ a b : ℝ, ∃ C ≥ 0, ∀ z : ℂ, z.«re» ∈ Icc a b → ‖F z‖ ≤ C / (1 + z.«im» ^ 2)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R3.H2 := by
  intro h1 h2 h3 K _ _ _ E _
  by_cases hd1 : Module.finrank ℚ K ≤ 1
  · exact h1 K E hd1
  · by_cases hd2 : Module.finrank ℚ K = 2
    · exact h2 K E hd2
    · exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R3_H2_R1
