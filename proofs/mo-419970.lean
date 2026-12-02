import OMAStatements.S_mo_419970

theorem OMA.solution : type_of% @OMA.S_mo_419970.main := by
  intro p k n hp
  obtain ⟨q, hq, hpq, hm⟩ := Nat.forall_exists_prime_gt_and_modEq n
    (pow_ne_zero k hp.ne_zero) (Nat.coprime_one_left (p ^ k))
  exact ⟨q, hpq, hq, hm⟩
