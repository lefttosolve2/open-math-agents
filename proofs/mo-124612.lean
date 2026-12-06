import OMAStatements.S_mo_124612

theorem OMA.solution : type_of% @OMA.S_mo_124612.main := by
  intro b t _
  refine ⟨?_, ?_⟩
  · simpa [mul_comm] using (((hasDerivAt_id t).const_mul (-b)).exp)
  · intro ht
    rw [abs_of_pos (Real.exp_pos _), Real.log_exp]
    field_simp
