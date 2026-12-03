import OMAStatements.S_mo_202012

namespace OMA.P_mo_202012

theorem solution : type_of% @OMA.S_mo_202012.main := by
  intro K h
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hmul : 2 * Real.log 2 ^ 2 < Real.log 3 * (Real.log 2 + K) := by
    have h1 := mul_lt_mul_of_pos_right h (mul_pos h2 h2)
    have h2ne : Real.log 2 ≠ 0 := h2.ne'
    have heq : Real.log 3 / Real.log 2 * (1 + K / Real.log 2) * (Real.log 2 * Real.log 2) =
        Real.log 3 * (Real.log 2 + K) := by
      field_simp [h2ne]
    linarith [heq]
  have hdiv : 2 * Real.log 2 ^ 2 / Real.log 3 < Real.log 2 + K := by
    rw [div_lt_iff₀ h3]
    linarith [hmul]
  linarith

end OMA.P_mo_202012

theorem OMA.solution : type_of% @OMA.S_mo_202012.main :=
  OMA.P_mo_202012.solution
