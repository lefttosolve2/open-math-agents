import OMAStatements.S_mse_2964402
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2964402.main := by
  intro x hx
  have hx1 : x - 1 ≠ 0 := by
    intro h
    apply hx
    exact ⟨1, by push_cast; linarith⟩
  rintro ⟨q, hq⟩
  apply hx
  have hq1 : (q : ℝ) ≠ 1 := by
    intro h
    rw [h, eq_comm, div_eq_one_iff_eq hx1] at hq
    linarith
  have hq1' : (q : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hq1
  refine ⟨(q + 1) / (q - 1), ?_⟩
  push_cast
  rw [div_eq_iff hq1']
  rw [eq_div_iff hx1] at hq
  linear_combination -hq
