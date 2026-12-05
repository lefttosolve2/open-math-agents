import OMAStatements.S_mo_402958

theorem OMA.solution : type_of% @OMA.S_mo_402958.main := by
  intro d a w ha
  have hsum : 0 ≤ ∑ j, (w j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (w j)
  have hle : a ≤ a + ∑ j, (w j) ^ 2 := by linarith
  exact ⟨one_div_pos.mpr (lt_of_lt_of_le ha hle), one_div_le_one_div_of_le ha hle⟩
