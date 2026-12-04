import OMAStatements.S_mse_2914620
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2914620.main := by
  intro x a h
  have h0 : Filter.Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 := h.mul h0
  rw [mul_zero] at h2
  refine h2.congr' (Filter.Eventually.of_forall fun n => ?_)
  rw [mul_comm (n : ℝ) (x n), mul_assoc, ← div_eq_mul_inv, Real.div_sqrt, mul_comm]
