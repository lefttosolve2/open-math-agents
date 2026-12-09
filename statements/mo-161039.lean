import Mathlib

/-!
# Angular distribution of a Gaussian vector with non-zero mean
Source: https://mathoverflow.net/questions/161039
The asker wants the distribution of `x / ‖x‖` when `x ~ N(μ, σ I)` (non-zero mean `μ`, covariance `σ I`)
in dimension `n`, generalizing the angular central Gaussian.  We prove that this distribution exists
and has an explicit density with respect to the surface measure on the unit sphere
(Mathlib's `Measure.toSphere` of Lebesgue measure, of total mass `n * vol(unit ball)`):
`g(u) = (2πσ)^(-n/2) * exp(-‖μ‖²/(2σ)) * ∫_0^∞ r^(n-1) * exp(-(r² - 2 r ⟨μ,u⟩)/(2σ)) dr`.
This is the classical projected normal distribution.
The Gaussian law is given by its explicit Lebesgue density `(2πσ)^(-n/2) exp(-‖x-μ‖²/(2σ))`.
-/

namespace OMA.S_mo_161039

open MeasureTheory

theorem main : ∀ (n : ℕ), 0 < n → ∀ (m : EuclideanSpace ℝ (Fin n)) (σ : ℝ), 0 < σ →
    ∀ S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1), MeasurableSet S →
      (volume.withDensity (fun x : EuclideanSpace ℝ (Fin n) =>
          ENNReal.ofReal ((2 * Real.pi * σ) ^ (-(n : ℝ) / 2) *
            Real.exp (-‖x - m‖ ^ 2 / (2 * σ)))))
        {x | x ≠ 0 ∧ ∃ u ∈ S, (u : EuclideanSpace ℝ (Fin n)) = ‖x‖⁻¹ • x}
      = ∫⁻ u in S, (ENNReal.ofReal ((2 * Real.pi * σ) ^ (-(n : ℝ) / 2) *
            Real.exp (-‖m‖ ^ 2 / (2 * σ))) *
          (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1) *
            Real.exp (-(r ^ 2 - 2 * r * inner ℝ m (u : EuclideanSpace ℝ (Fin n))) / (2 * σ)))))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  sorry

end OMA.S_mo_161039
