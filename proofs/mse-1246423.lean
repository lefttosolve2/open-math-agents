import OMAStatements.S_mse_1246423
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1246423.main := by
  intro a ha n hn
  rw [ha, ha]
  push_cast
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e1 : Real.exp ((n : ℝ) + 1) = Real.exp n * Real.exp 1 := Real.exp_add _ 1
  have e2 : Real.exp (2 * ((n : ℝ) + 1)) = (Real.exp n * Real.exp 1) ^ 2 := by
    rw [← e1, sq, ← Real.exp_add]
    congr 1
    ring
  have e3 : Real.exp (2 * (n : ℝ)) = Real.exp n ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [e1, e2, e3]
  have ht : 1 < Real.exp (n : ℝ) := by
    have := Real.add_one_le_exp (n : ℝ)
    linarith
  have hE : 1 < Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  generalize Real.exp (n : ℝ) = t at ht ⊢
  generalize Real.exp 1 = E at hE ⊢
  have ht0 : 0 < t := by linarith
  have hE0 : 0 < E := by linarith
  have htE : 1 < t * E := by nlinarith
  have d1 : 0 < (t * E) ^ 2 - 1 := by nlinarith [htE]
  have d2 : 0 < t ^ 2 - 1 := by nlinarith
  rw [div_le_div_iff₀ d1 d2]
  nlinarith [mul_pos (mul_pos ht0 (by linarith : (0 : ℝ) < E - 1)) (by positivity : (0 : ℝ) < E * t ^ 2 + 1)]
