import Mathlib

/-!
# Turn a growing 1D lattice of size $N(t)$ into a constant size lattice by change of variables

Source: https://mathoverflow.net/questions/424611
Credit: @marcusbuffett
-/

namespace OMA.S_mo_424611

open scoped BigOperators

open MeasureTheory

/-- A deterministic change of time taking at least two distinct values cannot
turn a Poisson growth process of positive rate into an almost surely constant
lattice size. -/
theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (rate : ℝ) (hrate : 0 < rate) (initial : ℕ) (arrivals : Ω → NNReal → ℕ)
    (law : ∀ (t : NNReal) (k : ℕ), μ {ω | arrivals ω t = k} =
      ENNReal.ofReal (Real.exp (-(rate * (t : ℝ))) *
        (rate * (t : ℝ)) ^ k / k.factorial))
    (τ : NNReal → NNReal) (hτ : ∃ s t, τ s ≠ τ t),
    ¬ (∀ᵐ ω ∂μ, ∀ s t, initial + arrivals ω (τ s) = initial + arrivals ω (τ t)) := by sorry

end OMA.S_mo_424611
