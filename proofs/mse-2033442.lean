import OMAStatements.S_mse_2033442
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2033442.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have h := Real.add_one_le_exp (x - 1)
    have e1 : Real.exp x = Real.exp (x - 1) * Real.exp 1 := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : x ≤ Real.exp (x - 1)) (Real.exp_pos 1).le]
  · intro x hx
    exact Real.log_le_sub_one_of_pos hx
  · intro y hy
    rw [Real.rpow_def_of_pos hy]
    apply Real.exp_le_exp.2
    have h := Real.log_le_sub_one_of_pos (div_pos hy (Real.exp_pos 1))
    rw [Real.log_div hy.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
    have h2 : Real.log y ≤ y / Real.exp 1 := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos 1).le
    rwa [div_mul_cancel₀ _ (Real.exp_pos 1).ne'] at h3
