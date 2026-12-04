import OMAStatements.S_mo_209768
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209768.main := by
  intro a b
  have hd : deriv (fun t : ℝ => a * t + b) = fun _ => a := by
    funext t
    have h := ((hasDerivAt_id t).const_mul a).add_const b
    simpa using h.deriv
  have hr : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨?_, ?_⟩
  · intro x
    rw [hd]
    simp
  · intro s
    simp only [hd, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    refine ⟨s / Real.sqrt (1 + a ^ 2), ?_, ?_⟩
    · show s / Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + a ^ 2) = s
      field_simp
    · intro y hy
      have hy' : y * Real.sqrt (1 + a ^ 2) = s := hy
      exact (eq_div_iff hr.ne').mpr hy'
