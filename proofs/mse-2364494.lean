import OMAStatements.S_mse_2364494
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2364494.main := by
  constructor
  intro e
  have hS : ∀ σ : Equiv.Perm (Fin 4), σ ^ 4 = 1 ∨ σ ^ 6 = 1 := by decide +kernel
  have h4 : (DihedralGroup.r 1 : DihedralGroup 12) ^ 4 ≠ 1 := by
    rw [DihedralGroup.r_one_pow]
    decide
  have h6 : (DihedralGroup.r 1 : DihedralGroup 12) ^ 6 ≠ 1 := by
    rw [DihedralGroup.r_one_pow]
    decide
  rcases hS (e (DihedralGroup.r 1)) with h | h
  · apply h4
    apply e.injective
    rw [map_pow, h, map_one]
  · apply h6
    apply e.injective
    rw [map_pow, h, map_one]
