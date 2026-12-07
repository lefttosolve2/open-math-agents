import OMAStatements.S_mo_273844

-- Reduction mo-273844.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_273844_R1

open OMA.S_mo_273844

def H1 : Prop := (∀ {Ω : Type} [m₀ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (m : MeasurableSpace Ω) (X : Ω → ℝ) (ε : ℝ),
      m ≤ m₀ → Integrable X μ → 0 < ε →
      μ.real {x | ε < ‖(μ[X | m]) x - X x‖} ≤ 2 * @approximationError Ω m₀ μ m X / ε)

def H2 : Prop := IsProbabilityMeasure uniform

def H3 : Prop := (∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      (uniform[signPayoff | information q]) =ᵐ[uniform] stopped q signPayoff ∧
      (uniform[(id : ℝ → ℝ) | information q]) =ᵐ[uniform] observation q ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        uniform.real {x | ε < ‖(uniform[signPayoff | information q]) x - signPayoff x‖} = q) ∧
      (∀ ε : ℝ, 0 < ε →
        uniform.real {x | ε < ‖(uniform[(id : ℝ → ℝ) | information q]) x - x‖} = max (q - ε) 0))

def H4 : Prop := (∀ q : ℕ → ℝ, Antitone q → (∀ n, 0 ≤ q n) → Tendsto q atTop (𝓝 0) →
      Monotone (fun n ↦ information (q n)) ∧ (⨆ n, information (q n)) = (inferInstance : MeasurableSpace ℝ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_273844.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_273844_R1
