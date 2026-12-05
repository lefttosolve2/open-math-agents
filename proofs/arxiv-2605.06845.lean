import OMAStatements.S_arxiv_2605_06845
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_06845.main := by
  intro x y M hx hy hM h1 h2
  have hlog : 1 / M ≤ Real.log x := (Real.le_log_iff_exp_le hx).2 h2
  have hlogpos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hlog
  have hM1 : 1 ≤ M * Real.log x := by
    rw [div_le_iff₀ hM] at hlog; linarith
  by_contra hc
  push Not at hc
  rw [lt_div_iff₀ (by positivity)] at hc
  have h3 : M * y * Real.log x < M * y * Real.log y := by nlinarith
  have h4 : Real.log x < Real.log y := lt_of_mul_lt_mul_left h3 (by positivity)
  have h5 : x < y := (Real.log_lt_log_iff hx hy).1 h4
  nlinarith [mul_le_mul_of_nonneg_left hM1 hy.le]
