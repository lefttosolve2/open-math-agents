import OMAStatements.S_mo_40472

theorem OMA.solution : type_of% @OMA.S_mo_40472.main := by
  intro n A B
  rw [sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.trace_mul_comm A (B * A), sub_self]
