import OMAStatements.S_mo_416101
import Mathlib

open CategoryTheory CategoryTheory.Limits Polynomial Matrix MvPolynomial
open scoped BigOperators TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_416101.main := by
  intro S V L I T ℓ β ρ₁ ρ₂ μ δ ρ α γ hD hR h1 h2
  unfold OMA.S_mo_416101.uCoefficient
  dsimp
  field_simp [hD, hR]
  unfold OMA.S_mo_416101.weightDenominator at *
  linear_combination (μ + δ) * h2 + δ * h1
