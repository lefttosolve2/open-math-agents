import Mathlib

/-!
# Score of a noised marginal equals the posterior mean of the conditional score
Source: https://mathoverflow.net/questions/451877
The asker asks why, in score-based SDE generative modelling (Song et al.), the optimal score
`E[∇ log p_{0t}(x(t) | x(0)) | x(t)]` (minimiser of the denoising score matching loss) equals
`∇ log p_t(x(t))`, with `p_t(x) = E_{x(0)} p_{0t}(x | x(0))`.
We prove it in R^d for an arbitrary initial law `μ` (any Borel probability measure, no density
assumed) and the Gaussian perturbation kernel `p_{0t}(y | x0) = N(y; m x0, σ² I)` that
appears in the paper (VE and VP SDEs, `m = m(t)`, `σ = σ(t)`).  The posterior law of `x(0)` given
`x(t) = x` has density `p_{0t}(x | x0) / p_t(x)` with respect to `μ`.
The claim: `p_t(x) > 0` and `∇ log p_t(x) = ∫ (p_{0t}(x|x0)/p_t(x)) • ∇_x log p_{0t}(x|x0) dμ(x0)`.
-/

namespace OMA.S_mo_451877

open MeasureTheory

/-- Gaussian perturbation kernel density `p_{0t}(y | x0)` on `R^d`, mean `m • x0`, variance `σ²`. -/
noncomputable def kernel (d : ℕ) (m σ : ℝ) (x0 y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖y - m • x0‖ ^ 2 / (2 * σ ^ 2))

/-- The marginal density `p_t(y) = ∫ p_{0t}(y | x0) dμ(x0)`. -/
noncomputable def marginal (d : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (m σ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x0, kernel d m σ x0 y ∂μ

theorem main : ∀ (d : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (m σ : ℝ), 0 < σ → ∀ x : EuclideanSpace ℝ (Fin d),
    0 < marginal d μ m σ x ∧
    gradient (fun y => Real.log (marginal d μ m σ y)) x =
      ∫ x0, (kernel d m σ x0 x / marginal d μ m σ x) •
        gradient (fun y => Real.log (kernel d m σ x0 y)) x ∂μ := by
  sorry

end OMA.S_mo_451877
