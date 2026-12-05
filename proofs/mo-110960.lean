import OMAStatements.S_mo_110960

theorem OMA.solution : type_of% @OMA.S_mo_110960.main := by
  intro F G δ h a b c d
  have h1 := abs_le.mp (h b d)
  have h2 := abs_le.mp (h a d)
  have h3 := abs_le.mp (h b c)
  have h4 := abs_le.mp (h a c)
  apply abs_le.mpr
  constructor <;> linarith