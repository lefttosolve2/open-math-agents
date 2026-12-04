import OMAStatements.S_mo_202012

theorem OMA.solution : type_of% @OMA.S_mo_202012.main := by
  intro K h
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  apply (sub_lt_iff_lt_add).2
  apply (div_lt_iff₀ h₃).2
  calc
    2 * (Real.log 2)^2 <
        (Real.log 3 / Real.log 2) * (1 + K / Real.log 2) * (Real.log 2)^2 :=
      mul_lt_mul_of_pos_right h (pow_pos h₂ 2)
    _ = (K + Real.log 2) * Real.log 3 := by
      field_simp [ne_of_gt h₂]
      ring
