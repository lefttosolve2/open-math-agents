import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R2.H3.R2.H3: hypothesis H3 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R2.H3.R2
-- Credit: @nickolasnielsen23
-- H3 := ∀ n p L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 → ∀ j ∈ Finset.Icc 1 L, p ^ j ≤ 2 * (n % p ^ j)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R2.H3 := by
  intro n p L hp hn hdvd j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjL : j ≤ L := (Finset.mem_Icc.mp hj).2
  have hd : p ^ j ∣ n + 1 := (pow_dvd_pow p hjL).trans hdvd
  have hq : 2 ≤ p ^ j := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
  obtain ⟨k, hk⟩ := hd
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; omega
    · exact h
  have h1 : n = p ^ j * (k - 1) + (p ^ j - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_add] at hk
    omega
  have h2 : n % p ^ j = p ^ j - 1 := by
    rw [h1, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h2]; omega

