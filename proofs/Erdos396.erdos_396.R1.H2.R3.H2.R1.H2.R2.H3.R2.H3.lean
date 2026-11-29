import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R2.H3.R2.H3: hypothesis H3 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R2.H3.R2
-- Credit: @ultimatechris
-- H3 := ∀ n p L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 → ∀ j ∈ Finset.Icc 1 L, p ^ j ≤ 2 * (n % p ^ j)

namespace OMA.P_Erdos396_mod

-- A prime power dividing n + 1 leaves n congruent to -1 modulo that power, hence twice the remainder is large.
lemma pow_le_two_mul_mod (n p L : ℕ) (hp : p.Prime) (hn : 0 < n) (hL : p ^ L ∣ n + 1) :
    ∀ j ∈ Finset.Icc 1 L, p ^ j ≤ 2 * (n % p ^ j) := by
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjL : j ≤ L := (Finset.mem_Icc.mp hj).2
  have hdvd : p ^ j ∣ n + 1 := (pow_dvd_pow p hjL).trans hL
  obtain ⟨m, hm⟩ := hdvd
  have hpj2 : 2 ≤ p ^ j := by
    have := Nat.one_lt_pow (by omega : j ≠ 0) hp.one_lt
    omega
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hm; omega
    · exact h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hn' : n = p ^ j * k + (p ^ j - 1) := by
    rw [Nat.mul_succ] at hm
    omega
  have hmod : n % p ^ j = p ^ j - 1 := by
    rw [hn', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  omega

end OMA.P_Erdos396_mod

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2.H3 := by
  intro n p L hp hn hL j hj
  exact OMA.P_Erdos396_mod.pow_le_two_mul_mod n p L hp hn hL j hj

