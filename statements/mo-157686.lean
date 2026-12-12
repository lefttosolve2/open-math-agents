import Mathlib.Probability.Distributions.Exponential

/-!
# Interarrival times of jumps of a Lévy process
Source: https://mathoverflow.net/questions/157686

Use the Poisson counting theorem for finite-mass sets of marks. Let A t n
be the event of no jump of size above cutoff n (cutoffs decrease to zero)
in (0,t], and r n its intensity. These are decreasing events. The input
is just the finite-cutoff void probability. The rates increase to the
total Lévy mass. The calculation applies afresh after any jump by the
strong Markov property in the finite-activity case.

For finite total mass λ we recover the survival function (including
the no-jump case λ = 0), and for λ > 0 identify the exponential law and
evaluate all density moments. Thus the mean is 1/λ and variance 1/λ².
For infinite activity almost surely there is a jump before every positive
deadline, so there is no first positive jump time. A diffuse Lévy measure
alone decides neither case.
-/

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Topology

namespace OMA.S_mo_157686

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : ℝ → ℕ → Set Ω) (r : ℕ → ℝ),
    (∀ t : ℝ, 0 < t → Antitone (A t) ∧ ∀ n, MeasurableSet (A t n) ∧
      P (A t n) = ENNReal.ofReal (exp (-(r n * t)))) →
    (∀ b : ℝ, 0 ≤ b → Tendsto r atTop (𝓝 b) →
      (∀ t : ℝ, 0 < t → P (⋂ n, A t n) = ENNReal.ofReal (exp (-(b*t)))) ∧
      (0 < b →
        (∀ t : ℝ, 0 < t → (P (⋂ n, A t n)).toReal = 1 - cdf (expMeasure b) t) ∧
        ∀ k : ℕ, IntegrableOn (fun s : ℝ => s^k * (b * exp (-(b*s)))) (Ioi 0) ∧
          (∫ s : ℝ in Ioi 0, s^k * (b * exp (-(b*s)))) = k.factorial / b^k)) ∧
    (Tendsto r atTop atTop → ∀ᵐ ω ∂P, ∀ q : ℚ, 0 < q → ∃ n, ω ∉ A q n) := by
  sorry

end OMA.S_mo_157686
