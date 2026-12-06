import OMAStatements.S_mo_427079

theorem OMA.solution : type_of% @OMA.S_mo_427079.main := by
  intro q _ a ha n
  exact Nat.forall_exists_prime_gt_and_eq_mod ha n
