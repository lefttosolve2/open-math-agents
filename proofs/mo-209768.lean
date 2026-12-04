import OMAStatements.S_mo_209768

theorem OMA.solution : type_of% @OMA.S_mo_209768.main := by
  intro a b
  have hd : deriv (fun t : ℝ => a * t + b) = fun _ => a := by
    funext x
    have : HasDerivAt (fun t : ℝ => a * t + b) a x := by
      simpa using ((hasDerivAt_id x).const_mul a).add_const b
    exact this.deriv
  refine ⟨fun x => ?_, fun s => ?_⟩
  · simp only [hd, deriv_const', zero_div]
  · simp only [hd, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hc : 0 < Real.sqrt (1 + a^2) := Real.sqrt_pos.2 (by positivity)
    refine ⟨s / Real.sqrt (1 + a^2), div_mul_cancel₀ s hc.ne', fun y hy => ?_⟩
    rw [eq_div_iff hc.ne']
    exact hy
