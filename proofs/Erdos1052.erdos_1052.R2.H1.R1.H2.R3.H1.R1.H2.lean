import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R1
-- Credit: @huddster2000
-- H2 := ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →     (1 + p ^ e).factorization 2 = 1

-- Proof idea: in both cases p ^ e is 1 mod 4, so 1 + p ^ e = 2 * m with m odd.

lemma OMA.pow_mod_four_eq_one (p e : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h : Even e ∨ p % 4 = 1) :
    p ^ e % 4 = 1 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  rcases h with ⟨k, rfl⟩ | h
  · have hsq : p ^ 2 % 4 = 1 := by
      have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases h4 with h4 | h4 <;> simp [Nat.pow_mod, h4]
    rw [← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow]
    norm_num
  · rw [Nat.pow_mod, h, one_pow]
    norm_num

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R1.H2 := by
  intro p e hp h2 h
  have hm := OMA.pow_mod_four_eq_one p e hp h2 h
  obtain ⟨m, hm1, hm2⟩ : ∃ m, 1 + p ^ e = 2 * m ∧ m % 2 = 1 := ⟨(1 + p ^ e) / 2, by omega, by omega⟩
  rw [hm1, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by omega)]
