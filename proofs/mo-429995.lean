import OMAStatements.S_mo_429995

theorem OMA.solution : type_of% @OMA.S_mo_429995.main := by
  intro n A P Q h k
  rw [Matrix.trace_mul_comm (P * A^k) Q, ← Matrix.mul_assoc, h, Matrix.one_mul]