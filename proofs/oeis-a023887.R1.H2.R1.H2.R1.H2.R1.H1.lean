import OMAReductions.R_oeis_a023887_R1_H2_R1_H2_R1_H2_R1


theorem OMA.solution : OMA.R_oeis_a023887_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h
  have e : (∑ j ∈ Finset.range 3, (3 : ℕ) ^ (j * 3 ^ (3 - 1))) = 109 * 3554497 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  rw [e] at h
  exact Nat.not_prime_mul (by norm_num) (by norm_num) h
