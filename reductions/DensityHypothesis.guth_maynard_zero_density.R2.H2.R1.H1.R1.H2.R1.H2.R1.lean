import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Quartic Sobolev Local Integral Majorant Bridge for `‖ζ(1/2 + it)‖⁴`

Reduces `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H1.R1.H2.R1.H2` to:
* `H1`: Unconditional 1D quartic Sobolev local integral inequality on the critical line:
  the explicit density
  `f(u) = 4 ‖ζ(1/2 + iu)‖⁴ + ‖ζ'(1/2 + iu)‖⁴`
  is continuous, nonnegative, and satisfies
  `‖ζ(1/2 + it)‖⁴ ≤ ∫_{t - 1/2}^{t + 1/2} f(u) du` for every `t ∈ ℝ`.
* `H2`: Continuous critical-line fourth-moment estimate (Ingham 1926) for `ζ` and `ζ'`:
  `∫_{-1}^{4T + 1} (4 ‖ζ(1/2 + iu)‖⁴ + ‖ζ'(1/2 + iu)‖⁴) du ≤ C₄ T (log T)⁵` for `T ≥ 2`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H1_R1_H2_R1_H2_R1


open Complex Finset MeasureTheory
open scoped BigOperators Real
open Complex MeasureTheory

/-- Singularity-free critical-line quartic Sobolev local integral majorant for `‖ζ(1/2 + it)‖⁴`. -/
def H1 : Prop :=
  let f : ℝ → ℝ := fun u =>
    4 * ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (u : ℂ))‖ ^ 4 +
      ‖deriv riemannZeta ((1 / 2 : ℂ) + Complex.I * (u : ℂ))‖ ^ 4
  Continuous f ∧ (∀ u : ℝ, 0 ≤ f u) ∧
    ∀ t : ℝ,
      ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 ≤
        ∫ u in (t - 1 / 2)..(t + 1 / 2), f u

/-- Continuous critical-line fourth-moment bound for `ζ(1/2 + iu)` and `ζ'(1/2 + iu)` on `[-1, 4T + 1]`. -/
def H2 : Prop :=
  ∃ C4 : ℝ, 0 < C4 ∧
    ∀ T : ℝ, 2 ≤ T →
      (∫ u in (-1 : ℝ)..(4 * T + 1),
        (4 * ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (u : ℂ))‖ ^ 4 +
          ‖deriv riemannZeta ((1 / 2 : ℂ) + Complex.I * (u : ℂ))‖ ^ 4)) ≤
        C4 * T * (Real.log T) ^ 5

theorem main : H1 → H2 →
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨hfCont, hfNN, hSob⟩ ⟨C4, hC4, hGlobal⟩
  refine ⟨C4, hC4, fun u =>
    4 * ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (u : ℂ))‖ ^ 4 +
      ‖deriv riemannZeta ((1 / 2 : ℂ) + Complex.I * (u : ℂ))‖ ^ 4,
    hfCont, hfNN, fun t _ht => hSob t, hGlobal⟩

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H1_R1_H2_R1_H2_R1
