import OMAStatements.S_mse_2222709
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2222709.main := by
  intro G _ a b h1 h2
  have h3 : a * b * (b * a) = 1 := by
    rw [h1, h2]
    group
  have h4 : b * a = a⁻¹ * b := by
    calc b * a = a⁻¹ * (a * b) * a := by group
      _ = a⁻¹ * (b * a⁻¹) * a := by rw [h1]
      _ = a⁻¹ * b := by group
  have h5 : a⁻¹ * b = a * b⁻¹ := by
    rw [← h4, h2]
  have h6 : a ^ 2 = b ^ 2 := by
    calc a ^ 2 = a * (a * b⁻¹) * b := by rw [sq]; group
      _ = a * (a⁻¹ * b) * b := by rw [h5]
      _ = b ^ 2 := by rw [sq]; group
  have h7 : a ^ 2 * b ^ 2 = 1 := by
    calc a ^ 2 * b ^ 2 = a * (a * b * (b * a)) * a⁻¹ := by rw [sq, sq]; group
      _ = 1 := by
        rw [h3]
        group
  constructor
  · rw [show a ^ 4 = a ^ 2 * a ^ 2 by group]
    nth_rewrite 2 [h6]
    exact h7
  · rw [show b ^ 4 = b ^ 2 * b ^ 2 by group]
    nth_rewrite 1 [← h6]
    exact h7
