import OMAStatements.S_mse_1429158
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1429158.main := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hne : (n : ℝ) + 2 ≠ 0 := hpos.ne'
  have e : (n : ℝ) / ((n : ℝ) + 2) - 1 = -(2 / ((n : ℝ) + 2)) := by
    first | (field_simp; ring) | field_simp
  have h2 : 2 < (N : ℝ) * ε := by
    first | exact (div_lt_iff₀ hε).mp hN | exact (div_lt_iff hε).mp hN
  rw [e, abs_neg, abs_of_pos (by positivity)]
  first | rw [div_lt_iff₀ hpos] | rw [div_lt_iff hpos]
  nlinarith [mul_le_mul_of_nonneg_right hn' hε.le]
