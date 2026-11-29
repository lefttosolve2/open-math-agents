import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R2.H1
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R2.H1 := by
  intro p e
  have h2 : ∀ k, p % 3 = 2 → p ^ k % 3 = if k % 2 = 0 then 1 else 2 := fun k hp => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp]; split_ifs <;> omega
  refine ⟨fun ⟨hp, k, hk⟩ => ?_, fun h => ?_⟩
  · subst hk; have := h2 (2 * k + 1) hp; split_ifs at this <;> omega
  · rcases h with hp | ⟨hp, k, hk⟩
    · have : p ^ e % 3 = 1 := by rw [Nat.pow_mod, hp, one_pow]; decide
      omega
    · subst hk; have := h2 (k + k) hp; split_ifs at this <;> omega
