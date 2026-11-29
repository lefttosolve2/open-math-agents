import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro m i p hm hp hi hd
  by_cases hpm : p ∣ m
  · induction i with
    | zero =>
      simpa using ((Nat.factorization_le_iff_dvd hm.ne' (Nat.centralBinom_ne_zero m)).2 hd p)
    | succ j ih =>
      have hprev := ih (by omega)
      have hunit : ¬ p ∣ m + (j + 1) := by
        intro h
        have hj := (Nat.dvd_add_right hpm).mp h
        have := Nat.le_of_dvd (Nat.succ_pos j) hj
        omega
      have he := congrArg (fun x : ℕ => x.factorization p)
        (Nat.succ_mul_centralBinom_succ (m + j))
      change ((m + j + 1) * (m + j + 1).centralBinom).factorization p =
        ((2 * (2 * (m + j) + 1)) * (m + j).centralBinom).factorization p at he
      rw [Nat.factorization_mul (by omega) (Nat.centralBinom_ne_zero _),
        Nat.factorization_mul (by positivity) (Nat.centralBinom_ne_zero _)] at he
      simp only [Finsupp.add_apply, Nat.add_assoc m j 1,
        Nat.factorization_eq_zero_of_not_dvd hunit, zero_add] at he
      exact hprev.trans (he.symm ▸ Nat.le_add_left _ _)
  · simp [Nat.factorization_eq_zero_of_not_dvd hpm]
