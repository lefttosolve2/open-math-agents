import OMAStatements.S_mo_433840

theorem OMA.solution : type_of% @OMA.S_mo_433840.main := ⟨by norm_num, fun b hb h => by
  rw [← mul_inv, Complex.star_def, Complex.mul_conj] at h
  have h2 : ((Complex.normSq b)⁻¹ : ℝ) = -1 := mod_cast h
  linarith [inv_pos.2 (Complex.normSq_pos.2 hb)]⟩
