import OMAStatements.S_arxiv_2605_06845
import Mathlib

open OMA.S_arxiv_2605_06845

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_06845.main := by
  intro x y M hx hy hM hxy hex
  have hlx : 1 / M ≤ Real.log x := (Real.le_log_iff_exp_le hx).mpr hex
  have hMl : 1 ≤ M * Real.log x := by
    have := mul_le_mul_of_nonneg_left hlx hM.le
    rwa [mul_one_div_cancel hM.ne'] at this
  have hlogx : 0 < Real.log x := by
    have : 0 < 1 / M := by positivity
    linarith
  have hylog : 0 < Real.log y := by
    have h1 : 0 < M * y * Real.log y := lt_of_lt_of_le hx hxy
    have h2 : 0 < M * y := mul_pos hM hy
    exact pos_of_mul_pos_right h1 h2.le
  have hy1 : 1 < y := (Real.log_pos_iff hy.le).mp hylog
  set t := x / (M * Real.log x) with ht
  have hD : 0 < M * Real.log x := by linarith
  have htpos : 0 < t := div_pos hx hD
  have htx : t ≤ x := div_le_self hx.le hMl
  have hft : t * Real.log t ≤ x / M := by
    have hlt : Real.log t ≤ Real.log x := Real.log_le_log htpos htx
    calc t * Real.log t ≤ t * Real.log x := mul_le_mul_of_nonneg_left hlt htpos.le
      _ = x / M := by rw [ht]; field_simp
  have hfy : x / M ≤ y * Real.log y := by
    rw [div_le_iff₀ hM]; linarith [hxy]
  by_contra hcon
  rw [not_le] at hcon
  have hlty : Real.log y < Real.log t := Real.log_lt_log hy hcon
  have : y * Real.log y < t * Real.log t := by
    calc y * Real.log y < t * Real.log y := mul_lt_mul_of_pos_right hcon hylog
      _ < t * Real.log t := mul_lt_mul_of_pos_left hlty htpos
  linarith
