import Mathlib

/-! Source: https://mathoverflow.net/questions/115003 -/

namespace OMA.S_mo_115003

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable def acceptedDensity {X : Type} (p q : X → ℝ≥0) (x y : X) : ℝ≥0∞ :=
  ↑(min (q y) (p y * q x / p x))

/-- A uniform lower bound on the ratio of an independent proposal density to the target density gives a geometric bound for the Metropolis–Hastings sampler. -/
theorem main : ∀ (X : Type) [MeasurableSpace X] (base : Measure X) (p q : X → ℝ≥0)
    (π ν : Measure X) [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    (K : Kernel X X) [IsMarkovKernel K] (r : ℝ≥0),
    0 < r → r < 1 → (∀ x, 0 < p x) → (∀ x, r * p x ≤ q x) →
    π = base.withDensity (fun x => (p x : ℝ≥0∞)) →
    K ∘ₘ π = π →
    (∀ x, base.withDensity (acceptedDensity p q x) ≤ K x) →
    ∀ (n : ℕ) (s : Set X), MeasurableSet s →
      let d := ((1 : ℝ≥0∞) - r) ^ n
      let mass := ((fun μ : Measure X => K ∘ₘ μ)^[n] ν) s
      mass ≤ π s + d ∧ π s ≤ mass + d := by sorry

end OMA.S_mo_115003
