import OMAReductions.R_oeis_a228143_R1

namespace OMA.R_oeis_a228143_R1_H1_R1

open OMA.S_oeis_a228143 MeasureTheory

def H1 : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
    (∀ k : ℕ, Integrable (fun t : ℝ => t^k) μ) ∧
    ∀ k : ℕ, ∫ t : ℝ, t^k ∂μ = (apery' k : ℝ)

def H2 : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
    (∀ k : ℕ, Integrable (fun t : ℝ => t^k) μ) ∧
    ∀ k : ℕ, ∫ t : ℝ, t^k ∂μ = (apery k : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a228143_R1.H1 := by
  intro h258 h259 f hf
  rcases hf with h | h
  · rw [h]
    exact h259
  · rw [h]
    exact h258

end OMA.R_oeis_a228143_R1_H1_R1
