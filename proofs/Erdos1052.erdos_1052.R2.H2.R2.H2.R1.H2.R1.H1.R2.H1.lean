import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H1_R2

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H1.R2.H1
-- Credit: @brandgoett2001

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H1_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H1_R2.H1
  intro p e hp hne hc
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hne)
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hpe : p ^ e % 4 = 1 := by
    rcases hc with ⟨k, rfl⟩ | h1
    · rw [← two_mul, pow_mul, Nat.pow_mod]
      have hsq : p ^ 2 % 4 = 1 := by
        rw [Nat.pow_mod]; rcases h4 with h | h <;> rw [h] <;> all_goals norm_num
      rw [hsq]; simp
    · rw [Nat.pow_mod, h1]; simp
  generalize p ^ e = y at hpe ⊢
  have hx : 1 + y = 2 * ((1 + y) / 2) := by omega
  have hm : ¬ 2 ∣ (1 + y) / 2 := by omega
  have hm0 : (1 + y) / 2 ≠ 0 := by omega
  rw [hx, Nat.factorization_mul two_ne_zero hm0, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hm]
