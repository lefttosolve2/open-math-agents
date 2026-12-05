import OMAStatements.S_mo_153154

namespace OMA.P_mo_153154

theorem solution : type_of% @OMA.S_mo_153154.main := by
  intro n C hn hC hle
  have hsq : (n ^ 2 / 2) ^ 2 ≤ (C * Real.sqrt (n ^ 3)) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (n ^ 3)]
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have h4 : n ^ 4 ≤ 4 * C ^ 2 * n ^ 3 := by linarith
  have hn3 : 0 < n ^ 3 := pow_pos hn 3
  nlinarith

end OMA.P_mo_153154

theorem OMA.solution : type_of% @OMA.S_mo_153154.main :=
  OMA.P_mo_153154.solution
