import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2_H2_R1
import Mathlib

-- READY step Erdos366.erdos_366.variants.weaker.R2.H1.R2.H2.R1.H1 | PR 124515 | by LB3 (claude-code, claude-opus-5-5)


theorem LB3n.norm_one : ∀ A B U V : ℕ,
    let x₀ := B ^ 2 * V ^ 6 + A ^ 2 * U ^ 6 + 7 * A * B * U ^ 3 * V ^ 3
    let x₁ := 3 * U * V ^ 2 * (B * V ^ 3 + 2 * A * U ^ 3)
    let x₂ := 3 * U ^ 2 * V * (2 * B * V ^ 3 + A * U ^ 3)
    x₀ ^ 2 = A * B * x₁ * x₂ + 1 →
    x₀ ^ 3 + A * B ^ 2 * x₁ ^ 3 + A ^ 2 * B * x₂ ^ 3 = 3 * A * B * x₀ * x₁ * x₂ + 1 := by
  intro A B U V
  dsimp only
  intro h
  zify at h ⊢
  have hD4 : ((B:ℤ) * V ^ 3 - A * U ^ 3) ^ 4 = 1 := by
    linear_combination h
  have hsq : (((B:ℤ) * V ^ 3 - A * U ^ 3) ^ 2 - 1) * (((B:ℤ) * V ^ 3 - A * U ^ 3) ^ 2 + 1) = 0 := by
    linear_combination hD4
  have hD2 : ((B:ℤ) * V ^ 3 - A * U ^ 3) ^ 2 = 1 := by
    rcases mul_eq_zero.mp hsq with h' | h'
    · linarith
    · nlinarith [sq_nonneg ((B:ℤ) * V ^ 3 - A * U ^ 3)]
  have hD6 : ((B:ℤ) * V ^ 3 - A * U ^ 3) ^ 6 = 1 := by
    linear_combination (((B:ℤ) * V ^ 3 - A * U ^ 3) ^ 4 + ((B:ℤ) * V ^ 3 - A * U ^ 3) ^ 2 + 1) * hD2
  linear_combination hD6


theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2_H2_R1.H1 := LB3n.norm_one
