import OMAStatements.S_mo_496970

-- Reduction mo-496970.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_496970_R1

open OMA.S_mo_496970

def H1 : Prop := (∀ μ ν, 0 ≤ fourierDist μ ν)

def H2 : Prop := (∀ μ ν, fourierDist μ ν = 0 ↔ μ = ν)

def H3 : Prop := (∀ μ ν, fourierDist μ ν = fourierDist ν μ)

def H4 : Prop := (∀ μ ν ξ, fourierDist μ ξ ≤ fourierDist μ ν + fourierDist ν ξ) ∧ (∀ (n : ℕ) (C : ℝ) (μ ν : ProbabilityMeasure ℝ), 0 < n → 0 ≤ C →
      (μ : Measure ℝ) (Set.Icc 0 1) = 1 → (ν : Measure ℝ) (Set.Icc 0 1) = 1 →
      TestBound (C / n) μ ν → fourierDist μ ν ≤ C / n)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_496970.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_496970_R1
