import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2.H2.R2
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H1 := ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R2.H1
  intro p e hp hp2 he
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h4 : p ^ e % 4 = 1 := by
    rcases he with ⟨k, rfl⟩ | h1
    · rw [← two_mul, pow_mul, Nat.pow_mod]
      have : p ^ 2 % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h | h <;> simp [Nat.pow_mod, h]
      rw [this]; simp
    · rw [Nat.pow_mod, h1]; simp
  have hm : (1 + p ^ e) % 4 = 2 := by omega
  have hne : 1 + p ^ e ≠ 0 := by omega
  apply le_antisymm
  · by_contra hc
    push_neg at hc
    have : 2 ^ 2 ∣ 1 + p ^ e := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mpr hc
    omega
  · apply (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp
    simp; omega
