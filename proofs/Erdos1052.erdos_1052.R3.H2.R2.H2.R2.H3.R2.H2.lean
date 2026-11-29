import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2
-- Credit: @Lexovian

private lemma pow_mod_three_of_one (x k : ℕ) (hx : x % 3 = 1) : x ^ k % 3 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hx]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2.H2 := by
  intro p e hp he
  obtain ⟨k, hk⟩ := he
  have hsq : (p ^ 2) % 3 = 1 := by rw [pow_two, Nat.mul_mod, hp]
  have hpe : p ^ e % 3 = 2 := by
    rw [hk, pow_succ, pow_mul, Nat.mul_mod, pow_mod_three_of_one _ _ hsq, hp]
  omega
