import OMAStatements.S_mo_410494

theorem OMA.solution : type_of% @OMA.S_mo_410494.main := by
  intro u
  dsimp
  let a : ℝ := 1/(Real.cosh u)^2
  let r : ℝ := a*Real.cosh u
  let h : ℝ := a*Real.cosh u*Real.sinh u
  change 0<a ∧ 0<r ∧ r^2+h^2=1 ∧ h/r=Real.sinh u ∧
    HasDerivAt (fun x : ℝ => a*Real.cosh (x/a)) (Real.sinh u) (a*u)
  have hc : 0 < Real.cosh u := Real.cosh_pos u
  have hc0 : Real.cosh u ≠ 0 := ne_of_gt hc
  have ha : 0<a := by dsimp [a]; positivity
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hr : 0<r := mul_pos ha hc
  have hsq := Real.cosh_sq_sub_sinh_sq u
  refine ⟨ha, hr, ?_, ?_, ?_⟩
  · dsimp [r,h,a]
    field_simp
    nlinarith [sq_nonneg ((Real.cosh u)^2)]
  · dsimp [r,h]
    field_simp
  · have hh := (((hasDerivAt_id (a*u)).div_const a).cosh).const_mul a
    simp only [id_eq] at hh
    have harg : (a*u)/a = u := by field_simp
    rw [harg] at hh
    have hcoef : a*(Real.sinh u*(1/a)) = Real.sinh u := by field_simp
    rw [hcoef] at hh
    exact hh