import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H1_R1
import Mathlib

/-!
# Unit-Interval Packing Bridge for the Discrete Critical-Line Fourth Moment

Reduces `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H1.R1.H2`
(`∑_{t ∈ W} ‖ζ(1/2 + it)‖⁴ ≤ C₄ T (log T)⁵` for `1`-separated `W ⊆ [0, 4T]`) to:
* `H1`: Disjoint unit-interval integral packing on `1`-separated subsets `W ⊆ [0, 4T]`:
  `∑_{t ∈ W} ∫_{t - 1/2}^{t + 1/2} f(u) du ≤ ∫_{-1}^{4T + 1} f(u) du` for every continuous
  nonnegative density `f : ℝ → ℝ`.
* `H2`: Continuous local-mean fourth-moment majorant `f : ℝ → ℝ` satisfying
  `‖ζ(1/2 + it)‖⁴ ≤ ∫_{t - 1/2}^{t + 1/2} f(u) du` (`t ≥ 0`) and
  `∫_{-1}^{4T + 1} f(u) du ≤ C₄ T (log T)⁵` (`T ≥ 2`).
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H1_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators

/-- Disjoint unit-interval integral packing for `1`-separated sets `W ⊆ [0, 4T]`. -/
def H1 : Prop :=
  ∀ (f : ℝ → ℝ), Continuous f → (∀ u : ℝ, 0 ≤ f u) →
    ∀ (T : ℝ) (W : Finset ℝ), 2 ≤ T →
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) →
      (∀ x ∈ W, 0 ≤ x ∧ x ≤ 4 * T) →
      (∑ t ∈ W, ∫ u in (t - 1 / 2)..(t + 1 / 2), f u) ≤
        ∫ u in (-1 : ℝ)..(4 * T + 1), f u

/-- Local unit-interval Sobolev majorant & continuous critical-line fourth-moment bound. -/
def H2 : Prop :=
  ∃ C4 : ℝ, 0 < C4 ∧ ∃ f : ℝ → ℝ,
    Continuous f ∧ (∀ u : ℝ, 0 ≤ f u) ∧
    (∀ t : ℝ, 0 ≤ t →
      ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 ≤
        ∫ u in (t - 1 / 2)..(t + 1 / 2), f u) ∧
    (∀ T : ℝ, 2 ≤ T →
      (∫ u in (-1 : ℝ)..(4 * T + 1), f u) ≤ C4 * T * (Real.log T) ^ 5)

theorem main : H1 → H2 →
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H1_R1.H2 := by
  intro hPack hMaj
  obtain ⟨C4, hC4, f, hfCont, hfNN, hLocal, hGlobal⟩ := hMaj
  refine ⟨C4, hC4, fun T W hT2 hSep hRange => ?_⟩
  calc
    (∑ t ∈ W, ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ^ 4)
        ≤ ∑ t ∈ W, ∫ u in (t - 1 / 2)..(t + 1 / 2), f u :=
          Finset.sum_le_sum fun t ht => hLocal t (hRange t ht).1
    _ ≤ ∫ u in (-1 : ℝ)..(4 * T + 1), f u :=
          hPack f hfCont hfNN T W hT2 hSep hRange
    _ ≤ C4 * T * (Real.log T) ^ 5 := hGlobal T hT2

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H1_R1_H2_R1
