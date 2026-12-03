import OMAStatements.S_mo_419970

theorem OMA.solution : type_of% @OMA.S_mo_419970.main := by
  intro p k n hp
  obtain ⟨q, hq, hn, hm⟩ := Nat.exists_prime_gt_modEq_one n (pow_ne_zero k hp.ne_zero)
  exact ⟨q, hq, hn, hm⟩
