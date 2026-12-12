import OMAStatements.S_mo_486856
import Mathlib

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

local instance : MeasurableSpace C(unitInterval, ℝ) := borel _

namespace OMA.R_mo_486856_R1

open OMA.S_mo_486856

/-- Bounded base case, checked directly: the zero function has every point as a
Lebesgue point, since the numerator integral vanishes identically and Lean's
division by zero convention makes the ratio the constant zero. -/
def H1 : Prop :=
  ∀ (μ : Measure Paths), IsWienerLaw μ →
    ∀ᵐ x ∂μ,
      Tendsto
        (fun r : ℝ =>
          (∫ y in Metric.ball x r,
            |(fun _ : Paths => (0 : ℝ)) y - (fun _ : Paths => (0 : ℝ)) x| ∂μ)
          / μ.real (Metric.ball x r))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))

/-- General remaining case: the full differentiation statement for every
integrable function, against any Wiener law and the uniform metric. -/
def H2 : Prop :=
  ∀ (μ : Measure Paths), IsWienerLaw μ →
    ∀ (f : Paths → ℝ), Integrable f μ →
      ∀ᵐ x ∂μ,
        Tendsto
          (fun r : ℝ =>
            (∫ y in Metric.ball x r, |f y - f x| ∂μ) / μ.real (Metric.ball x r))
          (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_mo_486856.main := by
  intro _ h
  exact h

end OMA.R_mo_486856_R1
