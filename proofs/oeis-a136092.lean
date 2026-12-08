import OMAStatements.S_oeis_a136092

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a136092.main) := by
  rintro ⟨hsum, -⟩
  have h0 := hsum 0
  have ha : OMA.S_oeis_a136092.a 0 = 1 := by decide
  rw [ha] at h0
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h0
