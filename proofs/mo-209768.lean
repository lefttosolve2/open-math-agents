import OMAStatements.S_mo_209768

theorem OMA.solution : type_of% @OMA.S_mo_209768.main := by
  intro a b
  have hd : deriv (fun t : ℝ => a * t + b) = fun _ => a := by
    funext x
    simpa using (((hasDerivAt_id x).const_mul a).add_const b).deriv
  rw [hd]
  refine ⟨by intro x; simp, ?_⟩
  intro s
  let c := Real.sqrt (1 + a ^ 2)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have he (x : ℝ) : (∫ _ in (0 : ℝ)..x, Real.sqrt (1 + a ^ 2)) = x * c := by simp [c]
  refine ⟨s / c, ?_, ?_⟩
  · change (∫ _ in (0 : ℝ)..(s / c), Real.sqrt (1 + a ^ 2)) = s
    rw [he, div_mul_cancel₀ _ hc.ne']
  · intro y hy
    change (∫ _ in (0 : ℝ)..y, Real.sqrt (1 + a ^ 2)) = s at hy
    rw [he] at hy
    exact (eq_div_iff hc.ne').2 hy
