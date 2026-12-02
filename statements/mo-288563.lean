import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! [Left to Solve](https://lefttosolve.com/p/mo-288563)
· [MathOverflow 288563](https://mathoverflow.net/questions/288563)

A half-space maximizes the 2-Wasserstein distance between the normalized
restrictions of standard Gaussian measure to the two halves of an equipartition.
Gaussian rotational invariance allows the chosen half-space to be a coordinate
half-space through the origin. -/

namespace OMA.S_mo_288563

open MeasureTheory
open scoped ENNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def gaussian (n : ℕ) : Measure (Space n) :=
  ProbabilityTheory.stdGaussian (Space n)

def halfSpace (n : ℕ) : Set (Space (n + 1)) :=
  { x | 0 ≤ x 0 }

noncomputable def conditioned {n : ℕ} (A : Set (Space n)) : Measure (Space n) :=
  (2 : ℝ≥0∞) • (gaussian n).restrict A

/-- The squared 2-Wasserstein distance, defined by the infimum over couplings. -/
noncomputable def wassersteinSquared {n : ℕ} (μ ν : Measure (Space n)) : ℝ≥0∞ :=
  sInf { cost | ∃ π : Measure (Space n × Space n),
    π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧
    cost = (∫⁻ xy, (edist xy.1 xy.2)^2 ∂π) }

def admissible {n : ℕ} (A : Set (Space n)) : Prop :=
  MeasurableSet A ∧ gaussian n A = 1 / 2 ∧ gaussian n Aᶜ = 1 / 2

theorem main :
    ∀ n : ℕ,
      admissible (halfSpace n) ∧
      ∀ A : Set (Space (n + 1)), admissible A →
        wassersteinSquared (conditioned A) (conditioned Aᶜ) ≤
          wassersteinSquared (conditioned (halfSpace n)) (conditioned (halfSpace n)ᶜ) := by
  sorry

end OMA.S_mo_288563
