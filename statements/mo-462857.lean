import Mathlib

/-!
# Sum of arrival times of Chinese Restaurant Process (CRP)

Source: https://mathoverflow.net/questions/462857
Credit: @jaredwilder

READING CHOICES
- The concentration parameter θ is the positive total mass of the atomless Dirichlet-process base measure.
- The finite sample has n ≥ 1 draws, numbered 1 through n; Fin n indexes them from 0.
- The process records only whether each draw creates a new species. Species labels are irrelevant to arrival times.
- In the Chinese Restaurant Process these innovation indicators are independent Bernoulli variables.
  For the draw at zero-based index i their probability is θ / (θ + i); in particular, the first is certain.
- The sum of the arrival times of the K_n distinct species equals the sum of i + 1 over the indices
  where an innovation occurs. This is the exact reindexing in the posted MathOverflow answer.
- The source's probability formula is read with its standard CRP time indexing:
  at one-based time t it is θ / (θ + t - 1), consistent with T₁ = 1.
- The expectation below is taken over the finite-dimensional distribution of these innovation indicators.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_462857

/-- Probability that draw number i + 1 introduces a previously unseen species. -/
noncomputable def crpP (θ : ℝ) (hθ : 0 < θ) (i : ℕ) : unitInterval :=
  ⟨θ / (θ + (i : ℝ)), by
    constructor
    · positivity
    · apply (div_le_one (by positivity)).2
      have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
      linarith⟩

/-- The exact finite-dimensional law of novel-species indicators for the CRP. -/
noncomputable def crpMeasure (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    Measure (Fin n → Bool) :=
  Measure.pi (fun i : Fin n => bernoulliMeasure true false (crpP θ hθ i.val))

/-- Sum of the arrival times T₁ + ... + T_{K_n}, indexed by new-species events. -/
def arrivalTimeTotal {n : ℕ} (ω : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, if ω i then (i.val + 1 : ℝ) else 0

/-- The exact expectation sought in the source question. -/
theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (θ : ℝ) (hθ : 0 < θ),
      (∫ ω, arrivalTimeTotal ω ∂crpMeasure n θ hθ) =
        ∑ i : Fin n, (i.val + 1 : ℝ) * (θ / (θ + (i.val : ℝ))) := by
  sorry

end OMA.S_mo_462857
