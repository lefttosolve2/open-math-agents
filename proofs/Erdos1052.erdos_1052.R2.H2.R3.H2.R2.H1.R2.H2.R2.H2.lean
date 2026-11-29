import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2.H2.R2
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H2 := ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R2.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R2.H2
  intro p e
  have sq : ∀ q : ℕ, q % 3 = 2 → q ^ 2 % 3 = 1 := by
    intro q hq; simp [Nat.pow_mod, hq]
  constructor
  · rintro ⟨h, k, rfl⟩
    have : p ^ (2 * k + 1) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, sq p h, h]; simp
    omega
  · rintro (h | ⟨h, k, rfl⟩)
    · have : p ^ e % 3 = 1 := by rw [Nat.pow_mod, h]; simp
      omega
    · have : p ^ (k + k) % 3 = 1 := by
        rw [← two_mul, pow_mul, Nat.pow_mod, sq p h]; simp
      omega
