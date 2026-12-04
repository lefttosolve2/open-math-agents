import OMAStatements.S_mo_416101
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416101.main := by
  intro S V L I T ℓ β ρ₁ ρ₂ μ δ ρ α γ hD hρ h1 h2
  have hD' : (1 - ℓ) * (μ + δ) + δ * ℓ ≠ 0 := hD
  have key : OMA.S_mo_416101.uCoefficient S V I T ℓ β ρ₁ ρ₂ μ δ ρ α γ =
      (δ * (ℓ * β * S * (I + ρ₁ * T) + ρ₂ * β * V * (I + ρ₁ * T) -
        (μ + δ) * L + ρ * T) +
       (μ + δ) * ((1 - ℓ) * β * S * (I + ρ₁ * T) + δ * L - (μ + α + γ) * I)) /
        ((1 - ℓ) * (μ + δ) + δ * ℓ) := by
    simp only [OMA.S_mo_416101.uCoefficient, OMA.S_mo_416101.weightDenominator]
    field_simp
    ring
  rw [key, h1, h2]
  simp
