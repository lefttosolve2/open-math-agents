import OMAStatements.S_mo_381136

theorem OMA.solution : type_of% @OMA.S_mo_381136.main := by
  intro n r hr
  have hr0 : r ≠ 0 := hr.ne'
  refine ⟨?_, fun u hu => ?_⟩
  · have h := ((hasDerivAt_id' (0:ℝ)).const_add r).inv (by simp [hr0])
    have h2 := h.const_mul (n:ℝ)
    have hfun : (fun u : ℝ => (n:ℝ) / (r + u)) = fun y => (n:ℝ) * (r + y)⁻¹ :=
      funext fun u => div_eq_mul_inv _ _
    rw [hfun]
    exact h2.congr_deriv (by rw [add_zero]; ring)
  · field_simp
    ring
