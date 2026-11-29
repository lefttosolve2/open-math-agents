import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R2
-- Credit: @huddster2000
-- H1 := ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

-- Proof idea: compute p ^ e mod 3 from p mod 3 and the parity of e.

lemma OMA.pow_odd_mod_three (p k : ℕ) (h : p % 3 = 2) : p ^ (2 * k + 1) % 3 = 2 := by
  have hsq : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod, h]
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, h]
  norm_num

lemma OMA.pow_even_mod_three (p k : ℕ) (h : p % 3 = 2) : p ^ (k + k) % 3 = 1 := by
  have hsq : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod, h]
  rw [← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow]
  norm_num

lemma OMA.pow_mod_three_of_one (p e : ℕ) (h : p % 3 = 1) : p ^ e % 3 = 1 := by
  rw [Nat.pow_mod, h, one_pow]
  norm_num

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R2.H1 := by
  intro p e
  constructor
  · rintro ⟨h, k, rfl⟩
    have := OMA.pow_odd_mod_three p k h
    omega
  · rintro (h | ⟨h, k, rfl⟩) hd
    · have := OMA.pow_mod_three_of_one p e h
      omega
    · have := OMA.pow_even_mod_three p k h
      omega
