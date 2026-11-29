import OMAStatements.S_mo_160648
import Mathlib

open OMA.S_mo_160648
open MeasureTheory ProbabilityTheory

/-!
True, using only the stated marginals (no independence is needed). Write
`Y = X - Phi(alpha X) + W`. Equal laws give `E[Y] = E[X]` (both are the integral of the identity
against the common law), and linearity gives `E[Y] = E[X] - E[Phi(alpha X)] + E[W]`, so
`E[Phi(alpha X)] = E[W]`, which is `p` because `W` has the Bernoulli law
`p δ_true + (1 - p) δ_false`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_160648.main := by
  intro Ω _ μ α p X W hX hΦ hw hXm hWm hYm hlaw hW
  have hY : ∫ ω, (X ω - normalCDF (α * X ω) + (if W ω then (1 : ℝ) else 0)) ∂μ = ∫ ω, X ω ∂μ := by
    have h1 := integral_map (μ := μ) hYm.aemeasurable (f := fun x : ℝ => x)
      aestronglyMeasurable_id
    have h2 := integral_map (μ := μ) hXm.aemeasurable (f := fun x : ℝ => x)
      aestronglyMeasurable_id
    rw [← h1, ← h2, hlaw]
  have hlin : ∫ ω, (X ω - normalCDF (α * X ω) + (if W ω then (1 : ℝ) else 0)) ∂μ =
      ∫ ω, X ω ∂μ - ∫ ω, normalCDF (α * X ω) ∂μ + ∫ ω, (if W ω then (1 : ℝ) else 0) ∂μ := by
    have hs : Integrable (fun ω => X ω - normalCDF (α * X ω)) μ := hX.sub hΦ
    rw [integral_add hs hw, integral_sub hX hΦ]
  have hWint : ∫ ω, (if W ω then (1 : ℝ) else 0) ∂μ = (p : ℝ) := by
    have h3 := integral_map (μ := μ) hWm.aemeasurable (f := fun b : Bool => if b then (1 : ℝ) else 0)
      (measurable_of_countable _).aestronglyMeasurable
    rw [← h3, hW, integral_bernoulliMeasure]
    simp
  linarith
