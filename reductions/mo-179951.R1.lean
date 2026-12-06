import OMAStatements.S_mo_179951

-- Reduction mo-179951.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_179951_R1

open OMA.S_mo_179951

def H1 : Prop := (∀ (g : ℝ → ℝ), Tendsto g atTop (𝓝 0) →
      ∃ (rate : ℕ → ℝ) (r₀ : ℝ), (∀ n, 0 < rate n) ∧ 0 < r₀ ∧
        Continuous (correlation rate) ∧ Tendsto (correlation rate) atTop (𝓝 0) ∧
        ∀ r ≥ r₀, g r ≤ correlation rate r)

def H2 : Prop := (∀ (rate : ℕ → ℝ), correlation rate 0 = 1 / 12 ∧ ∀ r, 0 ≤ correlation rate r)

def H3 : Prop := (∀ (Ω : Type*) (X : ℕ → ℝ → Ω → ℝ), (∀ n t ω, |X n t ω| ≤ 1) →
      ∀ t ω, 1 / 2 ≤ mixedIntensity X t ω ∧ mixedIntensity X t ω ≤ 3 / 2)

def H4 : Prop := (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → ℝ → Ω → ℝ) (rate : ℕ → ℝ), (∀ n t, Measurable (X n t)) →
      (∀ n t ω, |X n t ω| ≤ 1) → (∀ n t, (∫ ω, X n t ω ∂μ) = 0) →
      (∀ i j s t, (∫ ω, X i s ω * X j t ω ∂μ) =
        if j = i then Real.exp (-rate i * |s - t|) else 0) →
      ∀ s t : ℝ,
        (∫ ω, mixedIntensity X s ω ∂μ) = 1 ∧
        (∫ ω, mixedIntensity X s ω * mixedIntensity X t ω ∂μ) = 1 + correlation rate (s - t)) ∧ (∀ m : ℝ, HasSum (fun n => (-1 : ℝ) ^ n * poissonWeight m n) (Real.exp (-2 * m))) ∧ ((∀ u : ℝ, 0 ≤ oneSidedSymbol u ∧ oneSidedSymbol u ≤ 1) ∧ (∫ u, oneSidedSymbol u) = 1) ∧ (∀ r : ℝ, (∫ u : ℝ, (oneSidedSymbol u : ℂ) *
      Complex.exp (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I * (u : ℂ))) = lagKernel r) ∧ (∀ r : ℝ, repulsion r = 1 / (1 + (2 * Real.pi) ^ 2 * r ^ 2)) ∧ (∀ r : ℝ, 1 ≤ r →
      (1 / (1 + (2 * Real.pi) ^ 2)) / r ^ 2 ≤ repulsion r ∧
        repulsion r ≤ (1 / (2 * Real.pi) ^ 2) / r ^ 2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_179951.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_179951_R1
