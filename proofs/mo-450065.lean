import OMAStatements.S_mo_450065

-- Problem: mo-450065
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_450065.main := by
  intro X
  have hX : ∀ t, HasDerivAt X (-(9/4:ℝ)) t := fun t => (((hasDerivAt_id t).const_mul (9/4:ℝ)).const_sub (1/2:ℝ)).congr_deriv (by simp)
  refine ⟨by show (1/2:ℝ) - 9/4*0 = 1/2; norm_num, by show (1/2:ℝ) - 9/4*1 < 0; norm_num, fun t ht => ?_⟩
  have hm : max (t-1) 0 = 0 := max_eq_right (by linarith [ht.2])
  rw [hm]
  refine ⟨by show (1/2:ℝ) - 9/4*0 = 1/2; norm_num, (hX t).congr_deriv ?_⟩
  show -(9/4:ℝ) = ((1/2:ℝ) - 9/4*0)*(1-((1/2:ℝ) - 9/4*0))*(-9)
  norm_num
