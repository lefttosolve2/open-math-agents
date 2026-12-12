import OMAStatements.S_mse_1912782
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1912782.main := by
  intro a b ha hb h
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hane : (a : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hbne : (b : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have key : ((a : ℝ) + b) * (a * b) = a ^ 2 + b ^ 2 := by
    rw [h]
    field_simp <;> ring
  have s1 : (0 : ℝ) ≤ (a : ℝ) ^ 2 * (b - 1) := mul_nonneg (sq_nonneg _) (by linarith)
  have s2 : (0 : ℝ) ≤ (b : ℝ) ^ 2 * (a - 1) := mul_nonneg (sq_nonneg _) (by linarith)
  have z1 : (a : ℝ) ^ 2 * (b - 1) = 0 := by nlinarith
  have z2 : (b : ℝ) ^ 2 * (a - 1) = 0 := by nlinarith
  have hb1 : (b : ℝ) = 1 := by
    rcases mul_eq_zero.mp z1 with h0 | h0
    · nlinarith
    · linarith
  have ha1 : (a : ℝ) = 1 := by
    rcases mul_eq_zero.mp z2 with h0 | h0
    · nlinarith
    · linarith
  have ea : a = 1 := by exact_mod_cast ha1
  have eb : b = 1 := by exact_mod_cast hb1
  subst ea eb
  norm_num
