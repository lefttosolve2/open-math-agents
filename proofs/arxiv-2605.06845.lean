import OMAStatements.S_arxiv_2605_06845

namespace OMA.P_arxiv_2605_06845

open OMA.S_arxiv_2605_06845

theorem solution : type_of% @OMA.S_arxiv_2605_06845.main := by
  intro x y M hx hy hM hxy hexp
  have hlogx : 1 / M ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos (1 / M)) hexp
    rwa [Real.log_exp] at this
  have hMlogx : 1 ≤ M * Real.log x := by
    have := mul_le_mul_of_nonneg_left hlogx hM.le
    rwa [mul_one_div_cancel hM.ne'] at this
  have hlogx_pos : 0 < Real.log x := by nlinarith
  by_contra hlt
  push_neg at hlt
  have hy_lt_x : y < x := by
    have h1 : x / (M * Real.log x) ≤ x := div_le_self hx.le hMlogx
    linarith
  have hlogy_pos : 0 < Real.log y := by
    by_contra hle
    push_neg at hle
    have : M * y * Real.log y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hM.le hy.le) hle
    linarith
  have hlogy_lt : Real.log y < Real.log x := Real.log_lt_log hy hy_lt_x
  have h1 : M * y * Real.log y < M * (x / (M * Real.log x)) * Real.log x := by
    have hMy_lt : M * y < M * (x / (M * Real.log x)) := mul_lt_mul_of_pos_left hlt hM
    have hMy_pos : 0 < M * y := mul_pos hM hy
    nlinarith
  have h2 : M * (x / (M * Real.log x)) * Real.log x = x := by
    field_simp [hM.ne', hlogx_pos.ne']
  linarith


end OMA.P_arxiv_2605_06845

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_06845.main :=
  OMA.P_arxiv_2605_06845.solution
