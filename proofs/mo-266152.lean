import OMAStatements.S_mo_266152

namespace OMA.P_mo_266152

theorem solution : type_of% @OMA.S_mo_266152.main := by
  intro a b ha hb
  have h1 : b < Real.sqrt (a ^ 2 + b ^ 2) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have h2 : a < Real.sqrt (a ^ 2 + b ^ 2) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  constructor <;> linarith

end OMA.P_mo_266152

theorem OMA.solution : type_of% @OMA.S_mo_266152.main :=
  OMA.P_mo_266152.solution
