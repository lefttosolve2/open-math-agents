-- Credit: @deetilya
import OMAStatements.S_mo_393270

theorem OMA.solution : type_of% @OMA.S_mo_393270.main := by
  intro s c
  simp only [zero_mul, Real.sinh_zero, zero_div, Real.sin_zero, mul_zero]
