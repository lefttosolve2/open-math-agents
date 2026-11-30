import OMAStatements.S_mo_331710

-- Problem: mo-331710 (statement written in this run, statements/mo-331710.lean)
-- Credit: @julianibarz

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331710.main) := by
  intro h
  have hzero : ∃ m : ℕ, 0 < m ∧ (0 : ℚ) ^ m = 1 := by
    apply h ℚ (0 : ℚ)
    intro p hp _ n _
    have hpow (k : ℕ) : (0 : ℚ) ^ (p ^ k) = 0 :=
      zero_pow (pow_ne_zero k hp.ne_zero)
    refine ⟨0, 1, hp.not_dvd_one, ?_⟩
    simp [hpow]
  obtain ⟨m, hm, heq⟩ := hzero
  rw [zero_pow (Nat.ne_of_gt hm)] at heq
  exact zero_ne_one heq
