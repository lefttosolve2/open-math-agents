import OMAStatements.S_mo_236833

-- Problem: mo-236833
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_236833.main := by
  intro R _ p y z h n
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_add, h k, add_zero, pow_succ, mul_assoc]
