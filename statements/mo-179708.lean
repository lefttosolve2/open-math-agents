import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# An explicit Girsanov change of measure for two geometric Brownian drivers

Source: https://mathoverflow.net/questions/179708 (2014), using the Brownian
change of measure in Øksendal, Theorem 8.6.6, quoted by the questioner.

We give the requested construction on any finite time horizon with constant drift shift
`c`. A Brownian increment of duration `v` has density `gaussianPDFReal 0 v`.
On every partition, the positive terminal likelihood turns the joint density of the
increments into the product of the centered Gaussian densities of the shifted increments.
On any underlying sample space with Gaussian endpoint, the likelihood defines an equivalent
probability measure. The one-step integral identity at every past time is the martingale consistency condition.

With both geometric drivers starting at one, their values at time `t` are `asset t z`
and `asset t (z + c*t)`. Comparing the coefficients of dt and dZ gives the exact
compatibility conditions on the two trading coefficients. An explicit common process is
Y = Z, whose stochastic logarithm representation in the shifted driver subtracts c*t.
Its respective trading coefficients are the reciprocal asset prices and differ for c*t ≠ 0.
-/

namespace OMA.S_mo_179708

open scoped NNReal
open ProbabilityTheory MeasureTheory

noncomputable def likelihood (c t z : ℝ) : ℝ := Real.exp (-c*z - c^2*t/2)
noncomputable def asset (t z : ℝ) : ℝ := Real.exp (z-t/2)

theorem main : ∀ c : ℝ,
    (∀ t z : ℝ, 0 < likelihood c t z) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (T : ℝ≥0) (Z : Ω → ℝ),
      HasLaw Z (gaussianReal 0 T) P →
      let Q := P.withDensity (fun ω => ENNReal.ofReal (likelihood c T (Z ω)))
      IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q) ∧
    (∀ (t z : ℝ) (v : ℝ≥0), v ≠ 0 →
      (∫ x : ℝ, likelihood c (t+v) (z+x) * gaussianPDFReal 0 v x) = likelihood c t z) ∧
    (∀ (n : ℕ) (v : Fin n → ℝ≥0) (x : Fin n → ℝ), (∀ i, v i ≠ 0) →
      likelihood c (∑ i, (v i : ℝ)) (∑ i, x i) * (∏ i, gaussianPDFReal 0 (v i) (x i)) =
        ∏ i, gaussianPDFReal 0 (v i) (x i + c*v i)) ∧
    (∀ t z θ θ' α β : ℝ,
      (θ * asset t z = θ' * asset t (z+c*t) ∧ β = α + θ' * asset t (z+c*t) * c) ↔
        (θ' = θ * Real.exp (-c*t) ∧ β = α + θ * asset t z * c)) ∧
    (∀ t z : ℝ,
      Real.log (asset t z) + t/2 = z ∧
      Real.log (asset t (z+c*t)) + t/2 - c*t = z ∧
      (c*t ≠ 0 → (asset t z)⁻¹ ≠ (asset t (z+c*t))⁻¹)) := by
  sorry

end OMA.S_mo_179708
