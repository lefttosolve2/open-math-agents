import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2
-- Credit: @AdrianNO1
-- H2 := ∀ p e : ℕ, p % 3 = 2 → Odd e → 3 ∣ 1 + p ^ e

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2.H2 := by
  intro p e hp he
  obtain ⟨k, rfl⟩ := he
  have h : p ^ (2 * k + 1) % 3 = 2 := by
    rw [Nat.pow_mod, hp]
    induction k with
    | zero => rfl
    | succ k ih =>
      have h4 : 2 ^ (2 * (k + 1) + 1) = 2 ^ (2 * k + 1) * 4 := by ring
      rw [h4, Nat.mul_mod, ih]
  omega

