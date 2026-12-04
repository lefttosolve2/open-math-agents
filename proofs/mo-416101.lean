import OMAStatements.S_mo_416101
import Mathlib

open OMA.S_mo_416101

theorem OMA.solution : type_of% @OMA.S_mo_416101.main := by
  intro S V L I T ℓ β ρ₁ ρ₂ μ δ ρ α γ hD hr h1 h2
  have key : uCoefficient S V I T ℓ β ρ₁ ρ₂ μ δ ρ α γ =
      (δ * (ℓ * β * S * (I + ρ₁ * T) + ρ₂ * β * V * (I + ρ₁ * T) - (μ + δ) * L + ρ * T) +
       (μ + δ) * ((1 - ℓ) * β * S * (I + ρ₁ * T) + δ * L - (μ + α + γ) * I)) /
        weightDenominator μ δ ℓ := by
    unfold uCoefficient
    simp only
    field_simp
    unfold weightDenominator at *
    ring
  rw [key, h1, h2]; simp
