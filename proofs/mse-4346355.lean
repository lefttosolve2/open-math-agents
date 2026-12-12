import OMAStatements.S_mse_4346355
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4346355.main := by
  intro x
  have h1 := Real.add_one_le_exp x
  have h2 := Real.exp_one_gt_d9
  have hp := Real.exp_pos (-1 : ℝ)
  have hm : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have h3 : Real.exp (-1) ≤ 3 / 4 := by
    by_contra hc
    push_neg at hc
    nlinarith
  nlinarith [sq_nonneg (x + 1 / 2)]
