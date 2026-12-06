import OMAStatements.S_mo_427079

theorem OMA.solution : type_of% @OMA.S_mo_427079.main := by
  intro q _ a ha n
  obtain ⟨p, ⟨hp, hmod⟩, hgt⟩ := (Nat.infinite_setOfPred_prime_and_eq_mod ha).exists_gt n
  exact ⟨p, hgt, hp, hmod⟩
