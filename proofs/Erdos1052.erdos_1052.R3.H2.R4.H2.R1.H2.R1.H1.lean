import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H2_R1

private lemma odd_power_factor (a k : ℕ) :
    ∃ t : ℕ, 1 + (2*a+1)^(2*k+1) = (2*a+1+1)*(2*t+1) := by
  induction k with
  | zero => exact ⟨0, by ring⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + a * (2*a+1)^(2*k+1), ?_⟩
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add]
    nlinarith only [ht]

private lemma odd_factor (n t : ℕ) (hn : n ≠ 0) :
    (n * (2*t+1)).factorization 2 = n.factorization 2 := by
  rw [Nat.factorization_mul hn (by omega), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 2*t+1 by omega), add_zero]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H2_R1.H1 := by
  intro p e hp
  split_ifs with he
  · obtain ⟨a, rfl⟩ := hp
    obtain ⟨k, rfl⟩ := he
    obtain ⟨t, ht⟩ := odd_power_factor a k
    rw [ht, odd_factor _ _ (by omega)]
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp he
    obtain ⟨a, ha⟩ := (hp.pow : Odd (p ^ k))
    rw [hk, pow_add, ha, show 1 + (2*a+1)*(2*a+1) = 2*(2*(a*a+a)+1) by ring,
      odd_factor _ _ (by decide)]
    exact Nat.Prime.factorization_self Nat.prime_two
