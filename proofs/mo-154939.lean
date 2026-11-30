import OMAStatements.S_mo_154939

theorem OMA.solution : type_of% @OMA.S_mo_154939.main := by
  constructor
  · intro k hk σ c₁ c₂ hσ h1 h2 heq
    have s1 : Equiv.Perm.sign c₁ = -1 := by
      rw [Equiv.Perm.sign_of_cycleType, h1]
      simp [pow_succ, pow_mul]
    have s2 : Equiv.Perm.sign c₂ = -1 := by
      rw [Equiv.Perm.sign_of_cycleType, h2]
      simp [pow_succ, pow_mul]
    have s3 : Equiv.Perm.sign σ = -1 := by
      rw [Equiv.Perm.sign_of_cycleType, hσ, Multiset.sum_replicate, Multiset.card_replicate,
        smul_eq_mul, pow_add, pow_mul, hk.neg_one_pow]
      simp
    have h := congrArg Equiv.Perm.sign heq
    rw [Equiv.Perm.sign_mul, s1, s2, s3] at h
    exact absurd h (by decide)
  · decide +kernel
