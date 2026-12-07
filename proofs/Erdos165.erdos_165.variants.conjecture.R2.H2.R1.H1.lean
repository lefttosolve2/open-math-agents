import OMAReductions.R_Erdos165_erdos_165_variants_conjecture_R2_H2_R1
import Mathlib

open Filter SimpleGraph


theorem OMA.solution : OMA.R_Erdos165_erdos_165_variants_conjecture_R2_H2_R1.H1 := by
  intro hcore ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hjε : 1 < ((j : ℝ) + 1) * ε := by
    have := (div_lt_iff₀ hj1).mp hj
    linarith
  filter_upwards [hcore (j + 1), eventually_ge_atTop 2] with k hk hk2 n G hG hmin hT
  have h := hk n G hG hmin hT
  push_cast at h
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hlog : 0 < Real.log k := Real.log_pos (by linarith)
  have hK0 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  have key : ((j : ℝ) + 1) * (((n : ℝ) + 1) * (2 * Real.log k)) ≤
      ((j : ℝ) + 1) * ((1 + ε) * (k : ℝ) ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hjε.le hK0]
  exact le_of_mul_le_mul_left key hj1
