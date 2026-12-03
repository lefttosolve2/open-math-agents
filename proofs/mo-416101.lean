import OMAStatements.S_mo_416101
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_416101.main := by
  intro S V L I T ℓ β ρ₁ ρ₂ μ δ ρ α γ hD hρ h1 h2
  simp only [OMA.S_mo_416101.weightDenominator] at hD
  simp only [OMA.S_mo_416101.uCoefficient, OMA.S_mo_416101.weightDenominator]
  field_simp
  first
    | linear_combination δ * h1 + (μ + δ) * h2
    | linear_combination (-δ) * h1 - (μ + δ) * h2
    | linear_combination (μ + ρ) * (δ * h1 + (μ + δ) * h2)
    | linear_combination (-(μ + ρ)) * (δ * h1 + (μ + δ) * h2)
