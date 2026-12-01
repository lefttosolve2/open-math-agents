import OMAStatements.S_mo_301063

/- tr((A + Aᴴ)/2) = (tr A + conj(tr A))/2, whose real part is re(tr A). -/

theorem OMA.solution : type_of% @OMA.S_mo_301063.main := by
  intro n A
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose]
  simp [Complex.mul_re]
  ring
