import OMAStatements.S_mo_381136

theorem OMA.solution : type_of% @OMA.S_mo_381136.main := by
  intro n r hr
  refine ⟨?_, fun u hu => ?_⟩
  · have h := ((hasDerivAt_id (0:ℝ)).const_add r).inv (by simp; exact hr.ne')
    have h2 := h.const_mul (n : ℝ)
    refine (h2.congr_deriv (by simp; ring)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun u => by simp [div_eq_mul_inv]
  · field_simp
    ring
