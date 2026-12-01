import OMAStatements.S_mo_6429

theorem OMA.solution : type_of% @OMA.S_mo_6429.main := by
  intro h
  obtain ⟨A, hA⟩ := h (fun z : ℂ => if z = 2 then 1 else 0) 2
  have h00 := hA 0 0
  have h11 := hA 1 1
  rw [Matrix.adjugate_fin_two] at h00 h11
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val'] at h00 h11
  have e0 : (((0 : Fin 2) : ℕ) : ℂ) + 1 = (1 : ℂ) := by norm_num
  have e1 : (((1 : Fin 2) : ℕ) : ℂ) + 1 = (2 : ℂ) := by norm_num
  rw [e0] at h00
  rw [e1] at h11
  rw [if_neg (by norm_num : (1 : ℂ) ≠ 2), zero_mul] at h00
  rw [if_pos (rfl : (2 : ℂ) = 2), one_mul] at h11
  have hc : A 0 0 * A 1 1 = A 1 1 * A 0 0 := mul_comm _ _
  rw [h00, h11] at hc
  exact zero_ne_one hc
