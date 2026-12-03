import OMAStatements.S_mo_110960

namespace OMA.P_mo_110960

theorem solution : type_of% @OMA.S_mo_110960.main := by
  intro F G δ h a b c d
  have h1 := abs_le.mp (h b d)
  have h2 := abs_le.mp (h a d)
  have h3 := abs_le.mp (h b c)
  have h4 := abs_le.mp (h a c)
  rw [abs_le]
  constructor <;> linarith

end OMA.P_mo_110960

theorem OMA.solution : type_of% @OMA.S_mo_110960.main :=
  OMA.P_mo_110960.solution
