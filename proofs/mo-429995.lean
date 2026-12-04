import OMAStatements.S_mo_429995

theorem OMA.solution : type_of% @OMA.S_mo_429995.main := by
  intro n A P Q hQP k
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
