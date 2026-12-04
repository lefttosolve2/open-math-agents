import OMAStatements.S_mo_236833

theorem OMA.solution : type_of% @OMA.S_mo_236833.main := by
  intro R _ p y z h n
  induction n with
  | zero => simp only [pow_zero]
  | succ n ih =>
    calc
      p * (y + z) ^ (n + 1) = (p * (y + z) ^ n) * (y + z) := by
        rw [pow_succ, mul_assoc]
      _ = (p * y ^ n) * (y + z) := by rw [ih]
      _ = (p * y ^ n) * y := by rw [mul_add, h n, add_zero]
      _ = p * y ^ (n + 1) := by rw [pow_succ, mul_assoc]
