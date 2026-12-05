import OMAStatements.S_mse_4247238
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4247238.main := by
  ext c
  simp only [Set.mem_setOf_eq, Set.mem_Iic]
  constructor
  · intro h
    have := h 0
    norm_num at this
    linarith
  · intro hc x
    have e : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    have hp := Real.exp_pos x
    nlinarith [sq_nonneg (Real.exp x - 1), mul_nonneg (sub_nonneg.2 hc) hp.le]
