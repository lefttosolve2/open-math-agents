import OMAStatements.S_mo_332756

-- Reduction mo-332756.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_332756_R1

open OMA.S_mo_332756

def H1 : Prop := ∀ (Ω H : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (ℱ : Filtration ℕ mΩ) (f : ℕ → Ω → H) (L : ℝ), 0 < L →
      Martingale f ℱ μ →
      (∀ᵐ ω ∂μ, f 0 ω = 0) →
      (∀ n : ℕ, ∀ᵐ ω ∂μ, ‖f (n + 1) ω - f n ω‖ ≤ L) →
      ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε →
        (μ {ω | ∃ n ≥ N, ε ≤ ‖f n ω‖ / (n : ℝ)} ≤
          ENNReal.ofReal (2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * L ^ 2))))

def H2 : Prop := ∀ (Ω H : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (ℱ : Filtration ℕ mΩ) (f : ℕ → Ω → H) (L : ℝ), (ENNReal.ofReal (1 - 2 * Real.exp (-(N : ℝ) * ε ^ 2 / (2 * L ^ 2))) ≤
          μ {ω | ∀ n ≥ N, ‖f n ω‖ / (n : ℝ) < ε})

def H3 : Prop := ∀ (Ω H : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (ℱ : Filtration ℕ mΩ) (f : ℕ → Ω → H) (L : ℝ), (ENNReal.ofReal (1 - 2 * Real.exp (-(N : ℝ) / (2 * L ^ 2))) ≤
          μ {ω | ∀ n ≥ N, ‖f n ω‖ / (n : ℝ) ≤ 1})

def H4 : Prop := ∀ (Ω H : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (ℱ : Filtration ℕ mΩ) (f : ℕ → Ω → H) (L : ℝ), (μ {ω | ∃ n ≤ N, ε ≤ ‖f n ω‖} ≤
          ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * (N : ℝ) * L ^ 2))))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_332756.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_332756_R1
