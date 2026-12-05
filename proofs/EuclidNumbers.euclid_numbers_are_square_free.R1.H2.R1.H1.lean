import OMAReductions.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1

/-! The first six Euclid numbers are prime. For the tail, a square divisor gives
the forbidden product by casting the Euclid number into the residue ring. -/

private theorem prime_prefix (n : ℕ) (hn : n < 6) : (EuclidNumbers.Euclid n).Prime := by
  interval_cases n <;> norm_num [EuclidNumbers.Euclid, Finset.prod_range_succ]

theorem OMA.solution : OMA.R_EuclidNumbers_euclid_numbers_are_square_free_R1_H2_R1.H1 := by
  intro tail n q hq hle hd
  by_cases hn : n < 6
  · exact (Nat.squarefree_iff_prime_squarefree.mp
      (Nat.prime_iff.mp (prime_prefix n hn)).squarefree q hq) (by simpa [pow_two] using hd)
  · have hb := Nat.le_of_dvd (show 0 < EuclidNumbers.Euclid n by
        unfold EuclidNumbers.Euclid
        omega) hd
    apply tail n q (by omega) hq hle hb
    have hz := (ZMod.natCast_eq_zero_iff (EuclidNumbers.Euclid n) (q ^ 2)).2 hd
    simpa [EuclidNumbers.Euclid, add_comm, eq_neg_iff_add_eq_zero] using hz
