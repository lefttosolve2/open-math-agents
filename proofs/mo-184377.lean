import OMAStatements.S_mo_184377

namespace OMA.P_mo_184377

theorem solution : type_of% @OMA.S_mo_184377.main := by
  intro n A Z H P h0 hrec k
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [hrec k, ih]
    simp

end OMA.P_mo_184377

theorem OMA.solution : type_of% @OMA.S_mo_184377.main :=
  OMA.P_mo_184377.solution
