import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3_H3_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R3.H3.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R3.H3.R2
-- H1 := ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1
-- Proof from the identical step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H2.R2.H3.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3_H3_R2.H1 := by
  intro p e hp hp2 h
  have h4 : p ^ e % 4 = 1 := by
    rcases h with ⟨k, rfl⟩ | h
    · obtain ⟨j, rfl⟩ := hp.odd_of_ne_two hp2
      have : (2 * j + 1) ^ 2 % 4 = 1 := by ring_nf; omega
      rw [← two_mul, pow_mul, Nat.pow_mod, this, one_pow]; rfl
    · rw [Nat.pow_mod, h, one_pow]; rfl
  obtain ⟨m, hm⟩ : ∃ m, 1 + p ^ e = 2 * (2 * m + 1) := ⟨p ^ e / 4, by omega⟩
  rw [hm, Nat.factorization_mul two_ne_zero (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by omega)]

