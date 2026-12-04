import OMAStatements.S_mo_298284

theorem OMA.solution : type_of% @OMA.S_mo_298284.main := by
  intro c f d hc hf
  refine ⟨?_, fun hc1 hf0 => ?_⟩
  · exact (hf.mul (Real.hasStrictDerivAt_const_rpow hc 0).hasDerivAt).congr_deriv (by simp)
  · have hl : Real.log c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hc hc1
    intro h
    have h' : f 0 * Real.log c = 0 := by linarith
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact hf0 h''
    · exact hl h''
