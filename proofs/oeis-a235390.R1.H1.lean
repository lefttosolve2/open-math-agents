import OMAReductions.R_oeis_a235390_R1

theorem OMA.solution : OMA.R_oeis_a235390_R1.H1 := by
  intro k n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add, Finset.prod_range_succ]
    simp only [pow_add, ← Finset.mul_sum, ih]
    ring
