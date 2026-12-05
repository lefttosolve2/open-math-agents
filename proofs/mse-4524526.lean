import OMAStatements.S_mse_4524526
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4524526.main := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_Ioo, Real.sinh_pos_iff]
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x - 3)]
  · rintro ⟨h1, h2⟩
    nlinarith [mul_pos h1 (sub_pos.2 h2)]
