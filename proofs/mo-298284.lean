import OMAStatements.S_mo_298284
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_298284.main := by
  intro c f d hc hf
  constructor
  · simp_rw [Real.rpow_def_of_pos hc]
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul (Real.log c)).exp)
    simpa [Pi.mul_def] using hf.mul h
  · intro hc1 hf0 heq
    exact mul_ne_zero hf0 (Real.log_ne_zero_of_pos_of_ne_one hc hc1) (by linarith)
