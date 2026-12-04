import OMAStatements.S_mo_209768

-- Problem: mo-209768
-- Upstream: formal-conjectures statements/mo-209768.lean (declaration OMA.S_mo_209768.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. A line has zero curvature; arc length is x sqrt(1 + a^2), solved uniquely for x.
-/

theorem OMA.solution : type_of% @OMA.S_mo_209768.main := by
  intro a b
  have hd : ∀ t : ℝ, deriv (fun u : ℝ => a * u + b) t = a := fun t => by simp
  have hdd : ∀ x : ℝ, deriv (deriv (fun t : ℝ => a * t + b)) x = 0 := fun x => by
    rw [show deriv (fun t : ℝ => a * t + b) = fun _ => a from funext hd]
    simp
  refine ⟨fun x => by rw [hdd, zero_div], fun s => ?_⟩
  simp only [hd, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpos : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨s / Real.sqrt (1 + a ^ 2), by field_simp, fun y hy => ?_⟩
  rw [eq_div_iff hpos.ne']
  exact hy
