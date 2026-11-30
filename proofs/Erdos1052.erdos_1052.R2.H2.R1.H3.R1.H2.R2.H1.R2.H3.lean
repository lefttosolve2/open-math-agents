import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R2

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R2.H1.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R2.H1.R2
-- Credit: @synrize
-- H3 := ∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1)
--
-- For `a >= 1`, `2 ^ a` is even, so `2 ^ a + 1` is odd; an odd number is not divisible by 2,
-- hence its `2`-adic exponent is zero.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R2.H3 := by
  intro a ha
  have hpow : Even (2 ^ a) := (Nat.even_pow' (by omega)).mpr even_two
  have hodd : Odd (2 ^ a + 1) := hpow.add_one
  refine ⟨Nat.factorization_eq_zero_of_not_dvd ?_, hodd⟩
  intro hd
  exact hodd.not_two_dvd_nat (by simpa [Nat.add_comm] using hd)
