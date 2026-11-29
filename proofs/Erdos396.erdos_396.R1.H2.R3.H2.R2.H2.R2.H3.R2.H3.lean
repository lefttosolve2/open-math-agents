import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R2.H3.R2.H3: hypothesis H3 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R2.H3.R2
-- Credit: @AdrianNO1
-- H3 := ∀ n p L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 → ∀ j ∈ Finset.Icc 1 L, p ^ j ≤ 2 * (n % p ^ j)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R2.H3 := by
  intro n p L hp _ hdvd j hj
  obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
  have hm : 2 ≤ p ^ j := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hd : p ^ j ∣ n + 1 := (pow_dvd_pow p hjL).trans hdvd
  have hr : n % p ^ j < p ^ j := Nat.mod_lt _ (by omega)
  have hsum : p ^ j * (n / p ^ j) + (n % p ^ j + 1) = n + 1 := by
    linarith [Nat.div_add_mod n (p ^ j)]
  have h1 : p ^ j ∣ n % p ^ j + 1 := by
    rw [← hsum] at hd
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hd
  have := Nat.le_of_dvd (Nat.succ_pos _) h1
  omega

