import OMAStatements.S_mo_298284

theorem OMA.solution : type_of% @OMA.S_mo_298284.main := by
  intro c f d hc hf
  have hcpow : HasDerivAt (fun s : ℝ => c ^ s) (c ^ (0:ℝ) * Real.log c) 0 :=
    (Real.hasStrictDerivAt_const_rpow hc 0).hasDerivAt
  refine ⟨(hf.mul hcpow).congr_deriv (by simp), fun hc1 hf0 h => ?_⟩
  have hlog : Real.log c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hc hc1
  have : f 0 * Real.log c = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact hf0 h1
  · exact hlog h1
