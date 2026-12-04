import OMAStatements.S_mo_236833

theorem OMA.solution : type_of% @OMA.S_mo_236833.main := by
  intro R _ p y z hk n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_add, hk n, add_zero, mul_assoc]
