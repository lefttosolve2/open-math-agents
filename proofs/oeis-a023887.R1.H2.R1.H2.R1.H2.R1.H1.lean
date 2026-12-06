import OMAReductions.R_oeis_a023887_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a023887.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a023887.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ¬ (∑ j ∈ Finset.range 3, (3 : ℕ) ^ (j * 3 ^ (3 - 1))).Prime

theorem OMA.solution : OMA.R_oeis_a023887_R1_H2_R1_H2_R1_H2_R1.H1 := by
  have e : (∑ j ∈ Finset.range 3, (3 : ℕ) ^ (j * 3 ^ (3 - 1))) = 109 * 3554497 := by
    simp [Finset.sum_range_succ]
  unfold OMA.R_oeis_a023887_R1_H2_R1_H2_R1_H2_R1.H1
  rw [e]
  exact Nat.not_prime_mul (by norm_num) (by norm_num)

