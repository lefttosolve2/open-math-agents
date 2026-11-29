import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4.H1 := by
  refine ⟨fun p n hp hn h2 => ?_, fun k n p i hp _ _ _ _ hnd => ?_⟩
  · haveI : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.centralBinom,
      padicValNat_choose (p := p) (n := 2 * n) (k := n) (b := 1 + 1) (by omega)
        (Nat.log_lt_of_lt_pow (by omega) h2),
      Nat.Ico_succ_singleton, Finset.filter_singleton,
      show 2 * n - n = n by omega]
    simp only [pow_one, ← two_mul]
    split_ifs <;> simp
  · rw [Nat.factorization_eq_zero_of_not_dvd hnd]
    exact Nat.zero_le _
