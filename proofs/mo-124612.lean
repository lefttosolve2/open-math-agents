import OMAStatements.S_mo_124612

theorem OMA.solution : type_of% @OMA.S_mo_124612.main := by
  intro b t hb
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ => -b * s) (-b) t := by
      simpa using (hasDerivAt_id t).const_mul (-b)
    simpa [mul_comm] using h1.exp
  · intro ht
    rw [abs_of_pos (Real.exp_pos _), Real.log_exp]
    field_simp [ht]
