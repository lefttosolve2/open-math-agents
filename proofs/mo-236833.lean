import OMAStatements.S_mo_236833

namespace OMA.P_mo_236833

theorem solution : type_of% @OMA.S_mo_236833.main := by
  intro R _ p y z h n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_add, h k, add_zero, mul_assoc, ← pow_succ]

end OMA.P_mo_236833

theorem OMA.solution : type_of% @OMA.S_mo_236833.main :=
  OMA.P_mo_236833.solution
