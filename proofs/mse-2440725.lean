import OMAStatements.S_mse_2440725
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2440725.main := by
  intro a d g h hgh hS
  have key : ∀ n : ℕ, ∑ k ∈ Finset.range n, (a + k * d) = n * a + n * ((n : ℝ) - 1) / 2 * d := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [key, key] at hS
  rw [key]
  have hne : (g : ℝ) - h ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hgh)
  have h1 : ((g : ℝ) - h) * (a + ((g : ℝ) + h - 1) / 2 * d) = 0 := by linear_combination hS
  have h2 : a + ((g : ℝ) + h - 1) / 2 * d = 0 := (mul_eq_zero.mp h1).resolve_left hne
  push_cast
  linear_combination ((g : ℝ) + h) * h2
