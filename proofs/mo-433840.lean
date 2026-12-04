import OMAStatements.S_mo_433840

-- Problem: mo-433840
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_433840.main := by
  refine ⟨by simp, fun b hb h => ?_⟩
  have h1 : (b * star b)⁻¹ = -1 := by rw [mul_inv]; exact h
  have h2 : b * star b = -1 := by rw [← inv_inv (b * star b), h1]; norm_num
  have h3 : (Complex.normSq b : ℂ) = -1 := by rw [← h2]; exact (Complex.mul_conj b).symm
  have h4 := Complex.normSq_nonneg b
  have h5 : (Complex.normSq b : ℝ) = -1 := by exact_mod_cast h3
  linarith
