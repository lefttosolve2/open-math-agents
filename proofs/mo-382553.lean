import OMAStatements.S_mo_382553
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_382553.main := by
  intro r hr
  have h1 : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have h2 : ‖-(r : ℂ)‖ = r := by rw [norm_neg, h1]
  refine ⟨Metric.mem_ball_self hr, (r : ℂ), -(r : ℂ), ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 : (r : ℂ) = 0 := by linear_combination (1 / 2) * h
    exact hr.ne' (by exact_mod_cast h0)
  · exact mem_sphere_zero_iff_norm.mpr h1
  · exact mem_sphere_zero_iff_norm.mpr h2
  · intro u hu
    have hu' : ‖u‖ = r := mem_sphere_zero_iff_norm.mp hu
    exact le_of_eq (by rw [dist_zero_left, dist_zero_left, hu', h1])
  · intro u hu
    have hu' : ‖u‖ = r := mem_sphere_zero_iff_norm.mp hu
    exact le_of_eq (by rw [dist_zero_left, dist_zero_left, hu', h2])
