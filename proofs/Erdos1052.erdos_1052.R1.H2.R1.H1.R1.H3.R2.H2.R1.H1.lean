import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1
-- Credit: @AdrianNO1
-- H1 := ∀ p : ℕ, p.Prime → 3 ≤ p →     1 ≤ (1 + p).factorization 2 ∧       (p % 4 = 3 → 2 ≤ (1 + p).factorization 2) ∧       (p % 4 = 1 → (1 + p).factorization 2 = 1)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro p hp h3
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hne : 1 + p ≠ 0 := by omega
  have key : ∀ k : ℕ, 2 ^ k ∣ 1 + p ↔ k ≤ (1 + p).factorization 2 :=
    fun k => Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne
  refine ⟨?_, ?_, ?_⟩
  · exact (key 1).1 (by rw [pow_one]; omega)
  · intro h
    exact (key 2).1 (by norm_num; omega)
  · intro h
    apply le_antisymm
    · by_contra hc
      have := (key 2).2 (by omega)
      norm_num at this
      omega
    · exact (key 1).1 (by rw [pow_one]; omega)

