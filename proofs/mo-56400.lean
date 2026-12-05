import OMAStatements.S_mo_56400

namespace OMA.P_mo_56400

theorem solution : type_of% @OMA.S_mo_56400.main := by
  intro C hC
  refine ⟨C + 1, by linarith, by simp, ?_⟩
  have hpos : 0 < C + 1 := by linarith
  have hlt : C / (C + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
  have hsq : 0 < Real.sqrt (C + 1) := Real.sqrt_pos.mpr hpos
  nlinarith

end OMA.P_mo_56400

theorem OMA.solution : type_of% @OMA.S_mo_56400.main :=
  OMA.P_mo_56400.solution
