import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R1

/-! A prime divisor of the central binomial coefficient forces a carry when doubling. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R1.H1 := by
  intro n p i hp hip hin hdiv hbin
  have hu : i % p = n % p := (Nat.modEq_iff_dvd' hin).2 hdiv
  rw [Nat.mod_eq_of_lt hip] at hu
  by_contra! h
  have hd (r : ℕ) : 2 * ((n / p ^ r) % p) < p := by
    cases r with
    | zero => simpa [← hu] using h.1
    | succ r => exact h.2 _ (by omega)
  have hlow (r : ℕ) : 2 * (n % p ^ r) < p ^ r := by
    induction r with
    | zero => simp [Nat.mod_one]
    | succ r ih =>
      rw [pow_succ, Nat.mod_mul]
      have bound := Nat.mul_le_mul_left (p ^ r) (Nat.succ_le_of_lt (hd r))
      nlinarith
  have hpos := hp.factorization_pos_of_dvd (Nat.centralBinom_pos n).ne' hbin
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (Nat.lt_succ_self _)] at hpos
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
  have hc := (Finset.mem_filter.mp hr).2
  have := hlow r
  omega
