import OMAStatements.S_mo_410494

theorem OMA.solution : type_of% @OMA.S_mo_410494.main := by
  intro u
  let a := 1 / (Real.cosh u)^2
  let r := a * Real.cosh u
  change 0 < a ∧ 0 < r ∧ r^2 + (r * Real.sinh u)^2 = 1 ∧
    r * Real.sinh u / r = Real.sinh u ∧
    HasDerivAt (fun x : ℝ => a * Real.cosh (x / a)) (Real.sinh u) (a * u)
  have hc := Real.cosh_pos u
  have ha : 0 < a := one_div_pos.mpr (pow_pos hc _)
  have hr : 0 < r := mul_pos ha hc
  refine ⟨ha, hr, ?_, ?_, ?_⟩
  · have he : r = 1 / Real.cosh u := by
      dsimp [r, a]
      field_simp [hc.ne'] <;> ring
    have hi : 1 + Real.sinh u ^ 2 = Real.cosh u ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq u]
    rw [he]
    calc
      (1 / Real.cosh u)^2 + (1 / Real.cosh u * Real.sinh u)^2 =
          (1 + Real.sinh u ^ 2) / Real.cosh u ^ 2 := by
        field_simp [hc.ne'] <;> ring
      _ = 1 := by rw [hi, div_self (pow_ne_zero _ hc.ne')]
  · field_simp [hr.ne'] <;> ring
  · have hd : HasDerivAt (fun x : ℝ => x / a) (1 / a) (a * u) :=
      (hasDerivAt_id (a * u)).div_const a
    have harg : a * u / a = u := by field_simp [ha.ne'] <;> ring
    have hdval : a * (Real.sinh (a * u / a) * (1 / a)) = Real.sinh u := by
      rw [harg]
      field_simp [ha.ne'] <;> ring
    simpa only [hdval] using hd.cosh.const_mul a
