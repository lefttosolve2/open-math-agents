import OMAStatements.S_oeis_a227849

-- Problem: A227849 (the auxiliary parity property of Westbury's G_2 formula)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_oeis_a227849.main := by
  intro n
  unfold OMA.S_oeis_a227849.a
  split_ifs with h
  · have hn : (n : ℤ) % 2 = 0 := by omega
    rw [hn]
    omega
  · have hn : (n : ℤ) % 2 = 1 := by omega
    rw [hn]
    omega
