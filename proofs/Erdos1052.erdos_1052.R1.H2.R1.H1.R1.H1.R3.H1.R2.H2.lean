import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H1.R2.H2
-- Credit: @DPS0340

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2.H2 := by
  intro n _
  have hmod4_one : ∀ x k : ℕ, x % 4 = 1 → x ^ k % 4 = 1 := by
    intro x k hx; induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hx]
  have hv2_of_mod4 : ∀ y : ℕ, y % 4 = 2 → y.factorization 2 = 1 := by
    intro y hy
    have h2 : 2 ∣ y := Nat.dvd_of_mod_eq_zero (by omega)
    have h4 : ¬ 2 ^ 2 ∣ y := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
    have hge := Nat.prime_two.factorization_pos_of_dvd (by omega) h2
    have hlt : ¬ 2 ≤ y.factorization 2 := fun h => h4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h)
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p _ _ hp3
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (Nat.dvd_of_mod_eq_zero (by omega))
  · intro p _ _ hp7
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (Nat.dvd_of_mod_eq_zero (by omega))
  · intro q _ hq1
    apply hv2_of_mod4
    rw [Nat.add_mod, hmod4_one q _ hq1]
  · intro q hq hev
    obtain ⟨hq2, hqm⟩ := Finset.mem_erase.mp hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hqp.odd_of_ne_two hq2)
    have hqsq : q ^ 2 % 4 = 1 := by
      have : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases this with h | h <;> rw [sq, Nat.mul_mod, h]
    obtain ⟨k, hk⟩ := hev
    apply hv2_of_mod4
    rw [hk, ← two_mul, pow_mul, Nat.add_mod, hmod4_one (q ^ 2) k hqsq]
