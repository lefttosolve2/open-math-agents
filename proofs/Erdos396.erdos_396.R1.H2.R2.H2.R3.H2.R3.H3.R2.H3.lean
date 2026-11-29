import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H3.R2.H3
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2.H3 := by
  intro n p L hp hn hL j hj
  rw [Finset.mem_Icc] at hj
  have hm : 0 < p ^ j := pow_pos hp.pos j
  have hdvd : p ^ j ∣ n + 1 := (Nat.pow_dvd_pow p hj.2).trans hL
  have hmod : n % p ^ j = p ^ j - 1 := by
    have h := Nat.div_add_mod n (p ^ j)
    have h2 : n + 1 = p ^ j * (n / p ^ j) + (n % p ^ j + 1) := by linear_combination -h
    rw [h2] at hdvd
    have hd : p ^ j ∣ n % p ^ j + 1 :=
      (Nat.dvd_add_right (Nat.dvd_mul_right (p ^ j) (n / p ^ j))).mp hdvd
    have hle : n % p ^ j + 1 ≤ p ^ j := Nat.lt_iff_add_one_le.mp (Nat.mod_lt n hm)
    have hpos : 0 < n % p ^ j + 1 := Nat.succ_pos _
    have hge := Nat.le_of_dvd hpos hd
    omega
  have hpj : 2 ≤ p ^ j := by
    have h1 : p ^ 1 ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
    rw [pow_one] at h1
    have hp2 := hp.two_le
    omega
  rw [hmod]
  omega

