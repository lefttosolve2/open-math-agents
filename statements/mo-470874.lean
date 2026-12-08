import Mathlib

/-!
# Estimating an integral of the Green function in the plane

Source: https://mathoverflow.net/questions/470874
Credit: @bufoproover

Let Ω be a bounded, simply connected open subset of ℂ, and let d(z) be
the Euclidean distance from z to the frontier of Ω. For 0 < β < 1/2
and a pole z₀ ∈ Ω, consider the integral of d(z) ^ (-β) GΩ(z, z₀)
over Ω with respect to Lebesgue area.

For β = 0, the source identifies the integral with the expected time
for planar Brownian motion started at z₀ to hit the frontier, and obtains
an upper bound by a constant times d(z₀) ^ (1/2) diam(Ω) ^ (3/2).
For 0 < β < 1/2, the question asks for a quantitative upper bound that
implies that the integral tends to zero as z₀ approaches the frontier
from inside Ω. Since no rate is prescribed, the bound is stated as a
finite nonnegative function of d(z₀), allowed to depend on Ω and β,
that tends to zero at zero from the right.

With the Brownian normalization for generator (1/2)Δ, the Green
function is -log ‖φ(z)‖ / π off the pole, where φ is a holomorphic
bijection from Ω to the open unit disk sending z₀ to zero. The formula
is independent of the choice of φ. Lean takes Real.log 0 to be zero,
so the formula assigns zero at the pole without changing the integral.
The nonnegative Lebesgue integral is used so that the finite upper
bound also entails finiteness of the integral.
-/

namespace OMA.S_mo_470874

open MeasureTheory

def IsGreenFunction (Ω : Set ℂ) (z₀ : ℂ) (g : ℂ → ℝ) : Prop :=
  ∃ φ : ℂ → ℂ,
    DifferentiableOn ℂ φ Ω ∧
    Set.BijOn φ Ω (Metric.ball (0 : ℂ) 1) ∧
    φ z₀ = 0 ∧
    Set.EqOn g (fun z => -Real.log ‖φ z‖ / Real.pi) Ω

theorem main :
    ∀ (Ω : Set ℂ), IsOpen Ω → Bornology.IsBounded Ω → SimplyConnectedSpace ↥Ω →
    ∀ (β : ℝ), β ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      ∃ ω : ℝ → NNReal,
        Filter.Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        ∀ z₀ ∈ Ω, ∃ g : ℂ → ℝ,
          IsGreenFunction Ω z₀ g ∧
          lintegral (volume.restrict Ω)
              (fun z => ENNReal.ofReal (Real.rpow (Metric.infDist z (frontier Ω)) (-β) * g z))
            ≤ (ω (Metric.infDist z₀ (frontier Ω)) : ENNReal) := by
  sorry

end OMA.S_mo_470874
