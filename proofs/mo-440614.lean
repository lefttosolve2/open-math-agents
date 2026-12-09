import OMAStatements.S_mo_440614

theorem OMA.solution : type_of% @OMA.S_mo_440614.main := by
  intro a ha n
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast [ha n, ih, Nat.factorial_succ]
    ring
