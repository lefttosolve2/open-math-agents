import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1.H2.R1.H2.R2 of step
-- WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the single-center Taylor-jet parity vanishing of the weighted log-theta profile by the
degree `[K : ℚ]` of the base number field:
- `H1`: degree at most `1` (rational base field, where the auxiliary integral kernel reduces to the
  classical exponential theta weight).
- `H2`: quadratic number fields `[K : ℚ] = 2`, where the kernel is a one-dimensional integral.
- `H3`: higher-degree number fields `3 ≤ [K : ℚ]`, requiring the multi-dimensional integral kernel.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1_H2_R2

open MeasureTheory

/-- Taylor-jet parity vanishing for curves over number fields of degree at most `1`. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K ≤ 1 →
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    ∃ k : ℝ, 0 < k ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ n : ℕ, ((-1 : ℂ)^n - ε) *
        iteratedDeriv n (fun t : ℝ ↦ ((k * Real.«exp» t : ℝ) : ℂ) * θ (k * Real.«exp» t)) 0 = 0

/-- Taylor-jet parity vanishing for curves over quadratic number fields (`[K : ℚ] = 2`). -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    ∃ k : ℝ, 0 < k ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ n : ℕ, ((-1 : ℂ)^n - ε) *
        iteratedDeriv n (fun t : ℝ ↦ ((k * Real.«exp» t : ℝ) : ℂ) * θ (k * Real.«exp» t)) 0 = 0

/-- Taylor-jet parity vanishing for curves over number fields of degree at least `3`. -/
def H3 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    ∃ k : ℝ, 0 < k ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ n : ℕ, ((-1 : ℂ)^n - ε) *
        iteratedDeriv n (fun t : ℝ ↦ ((k * Real.«exp» t : ℝ) : ℂ) * θ (k * Real.«exp» t)) 0 = 0

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 K _ _ _ E _
  by_cases hd1 : Module.finrank ℚ K ≤ 1
  · exact h1 K E hd1
  · by_cases hd2 : Module.finrank ℚ K = 2
    · exact h2 K E hd2
    · exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R1_H2_R1_H2_R2
