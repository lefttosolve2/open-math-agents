import OMAStatements.S_mo_427079

theorem OMA.solution : type_of% @OMA.S_mo_427079.main := by
  intro q _ a ha n
  obtain ⟨p, h1, h2, h3⟩ := Nat.forall_exists_prime_gt_and_eq_mod ha n
  exact ⟨p, h1, h2, h3⟩
