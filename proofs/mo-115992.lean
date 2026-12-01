import OMAStatements.S_mo_115992
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_115992.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have h : Continuous (fun t : ℝ => 2*t) := by fun_prop
    rw [intervalIntegral.integral_sub (h.intervalIntegrable 0 x) (g := fun _ : ℝ => (1:ℝ)) (continuous_const.intervalIntegrable 0 x), intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    simp <;> ring
  · intro x hx h1
    apply abs_le.mpr
    constructor
    · nlinarith [sq_nonneg (x - 1/2)]
    · nlinarith [mul_nonneg hx (sub_nonneg.mpr h1)]
  · norm_num