import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R1.H2.R1.H2.R2.H1
-- Credit: @Kaarssteun

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro p X hp
  have h := Nat.factorization_choose (p := p) (n := 2 * X) (k := X) (b := Nat.log p (2 * X) + 1) hp
    (by omega) (Nat.lt_succ_self _)
  have e : 2 * X - X = X := by omega
  rw [e] at h
  rw [Nat.centralBinom_eq_two_mul_choose, h, Finset.card_filter]
  have hI : Finset.Ico 1 (Nat.log p (2 * X) + 1) = Finset.Icc 1 (Nat.log p (2 * X)) := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hI]
  apply Finset.sum_le_sum
  intro j _
  have hP : 0 < p ^ j := pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)
  split_ifs with hc
  · have h1 : 2 * X = (X % p ^ j + X % p ^ j) + p ^ j * (2 * (X / p ^ j)) := by
      have := Nat.mod_add_div X (p ^ j)
      linarith
    have h2 : (2 * X) / p ^ j = (X % p ^ j + X % p ^ j) / p ^ j + 2 * (X / p ^ j) := by
      rw [h1, Nat.add_mul_div_left _ _ hP]
    have h3 : 1 ≤ (X % p ^ j + X % p ^ j) / p ^ j := (Nat.one_le_div_iff hP).mpr hc
    omega
  · exact Nat.zero_le _
