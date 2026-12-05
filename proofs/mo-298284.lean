import OMAStatements.S_mo_298284

namespace OMA.P_mo_298284

theorem solution : type_of% @OMA.S_mo_298284.main := by
  intro c f d hc hf
  constructor
  · have hrpow := (hasDerivAt_id (0 : ℝ)).const_rpow hc
    have hmul := hf.fun_mul hrpow
    simpa [Real.rpow_zero, mul_comm, mul_left_comm, mul_assoc] using hmul
  · intro hc1 hf0 heq
    have hlog : Real.log c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hc hc1
    have h0 : f 0 * Real.log c = 0 := by linarith
    exact (mul_ne_zero hf0 hlog) h0

end OMA.P_mo_298284

theorem OMA.solution : type_of% @OMA.S_mo_298284.main :=
  OMA.P_mo_298284.solution
