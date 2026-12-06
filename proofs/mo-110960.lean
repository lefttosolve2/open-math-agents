import OMAStatements.S_mo_110960

theorem OMA.solution : type_of% @OMA.S_mo_110960.main := fun F G δ h a b c d => by
  have := abs_le.1 (h b d); have := abs_le.1 (h a d); have := abs_le.1 (h b c); have := abs_le.1 (h a c)
  rw [abs_le]; constructor <;> linarith
