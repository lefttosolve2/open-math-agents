import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R3.H3.R2.H3: hypothesis H3 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R3.H3.R2
-- Credit: @tjbanks
-- H3 := ∀ n p L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 → ∀ j ∈ Finset.Icc 1 L, p ^ j ≤ 2 * (n % p ^ j)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3_H3_R2.H3 := by
  intro n p L hp _ hL j hj
  have hj1 := Finset.mem_Icc.mp hj
  have hdvd : p ^ j ∣ n + 1 := (pow_dvd_pow p hj1.2).trans hL
  have h2 : 2 ≤ p ^ j := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hlt : n % p ^ j < p ^ j := Nat.mod_lt _ (by omega)
  have hd2 : p ^ j ∣ n % p ^ j + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hdvd ⊢
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact hdvd
  have hle : p ^ j ≤ n % p ^ j + 1 := Nat.le_of_dvd (Nat.succ_pos _) hd2
  omega

