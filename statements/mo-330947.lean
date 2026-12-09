import Mathlib

/-!
# Can we approximate harmonic maps which are a.e. orientation-preserving with maps which preserve orientation globally?
Source: https://mathoverflow.net/questions/330947

The question asks whether every harmonic map with almost everywhere positive Jacobian has
harmonic approximants with everywhere positive Jacobian converging in W¹,² on the unit ball.
The answer is negative, already in dimension two. The counterexample is complex squaring.
We identify the real plane with ℂ, use the columns in the real basis (1, i) for the Jacobian,
and use the squared W¹,² error given by the sum of the squared norms of the value and the two
first partial derivatives. The site post shows no answer.
-/

namespace OMA.S_mo_330947

open Filter MeasureTheory InnerProductSpace
open scoped ENNReal Topology

def disk : Set ℂ := Metric.ball 0 1

def closedDisk : Set ℂ := Metric.closedBall 0 1

noncomputable def jacobian (D : ℂ →L[ℝ] ℂ) : ℝ :=
  (D 1).re * (D Complex.I).im - (D 1).im * (D Complex.I).re

noncomputable def energy (F f : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ z in disk, ENNReal.ofReal
    (‖F z - f z‖ ^ 2 +
      ‖fderiv ℝ F z 1 - fderiv ℝ f z 1‖ ^ 2 +
      ‖fderiv ℝ F z Complex.I - fderiv ℝ f z Complex.I‖ ^ 2)

theorem main :
    ∃ f : ℂ → ℂ,
      HarmonicOnNhd f disk ∧
      AnalyticOnNhd ℝ f disk ∧
      ContDiffOn ℝ (⊤ : ℕ∞) f closedDisk ∧
      (∀ᵐ z ∂volume.restrict closedDisk, 0 < jacobian (fderivWithin ℝ f closedDisk z)) ∧
      ¬ ∃ F : ℕ → ℂ → ℂ,
        (∀ n, HarmonicOnNhd (F n) disk ∧ DifferentiableOn ℝ (F n) closedDisk ∧
          ∀ z ∈ closedDisk, 0 < jacobian (fderivWithin ℝ (F n) closedDisk z)) ∧
        (∀ n, energy (F n) f < ⊤) ∧
        Tendsto (fun n => energy (F n) f) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_330947
