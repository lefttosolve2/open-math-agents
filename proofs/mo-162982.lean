import OMAStatements.S_mo_162982
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_162982.main := by
  intro m b a c x δ hax hxc
  have hxa : x - a ≠ 0 := by linarith
  have hcx : c - x ≠ 0 := by linarith
  refine ⟨by ring, fun y => ?_, ?_, ?_⟩
  · have := ((hasDerivAt_id y).const_mul m).add_const b
    exact this.deriv.trans (by simp)
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
