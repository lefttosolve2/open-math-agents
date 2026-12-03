import OMAStatements.S_mo_410494

theorem OMA.solution : type_of% @OMA.S_mo_410494.main := by
  intro u
  let a := 1 / (Real.cosh u) ^ 2
  let r := a * Real.cosh u
  let h := r * Real.sinh u
  have hc := Real.cosh_pos u
  have ha : 0 < a := by dsimp [a]; positivity
  have hr : 0 < r := mul_pos ha hc
  change 0 < a ∧ 0 < r ∧ r ^ 2 + h ^ 2 = 1 ∧ h / r = Real.sinh u ∧ _
  refine ⟨ha, hr, ?_, ?_, ?_⟩
  · have he : r = 1 / Real.cosh u := by
      dsimp [r, a]
      field_simp
    change r ^ 2 + (r * Real.sinh u) ^ 2 = 1
    rw [he]
    field_simp
    nlinarith [Real.cosh_sq_sub_sinh_sq u]
  · dsimp [h]
    field_simp
  · have hx : a * u / a = u := by field_simp
    have hlin : HasDerivAt (fun x : ℝ => x / a) (1 / a) (a * u) :=
      (hasDerivAt_id (a * u)).div_const a
    have he : a * (Real.sinh (a * u / a) * (1 / a)) = Real.sinh u := by
      rw [hx, one_div, mul_left_comm, mul_inv_cancel₀ ha.ne', mul_one]
    simpa only [he] using hlin.cosh.const_mul a
