import OMAStatements.S_mo_162066

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_162066.main := by
  intro p q P Q ⟨A, B, hP, hQ⟩
  subst hP
  subst hQ
  rw [Matrix.trace_mul_comm]
