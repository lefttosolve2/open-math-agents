import OMAStatements.S_mo_209768
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209768.main := by
  intro a b
  have hd : deriv (fun t : ℝ => a * t + b) = fun _ => a := by
    funext t
    exact (((hasDerivAt_id' t).const_mul a).add_const b).deriv.trans (by ring)
  rw [hd]
  refine ⟨fun x => by simp, fun s => ?_⟩
  have hc : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  refine ⟨s / Real.sqrt (1 + a ^ 2), by field_simp, fun y hy => ?_⟩
  field_simp
  linarith
