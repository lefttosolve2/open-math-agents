import OMAReductions.R_oeis_a302920_R1

theorem OMA.solution : OMA.R_oeis_a302920_R1.H2 := by
  rintro n a b hn hpos hlt ⟨t, ht⟩
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have htpos : 0 < t := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hn'.le h)) (ht ▸ hpos)
  have htlt : t < 3 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h hn'.le]
  rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
  · exact ⟨a, b, by simpa using ht⟩
  · have he : Even (a ^ 2) := ⟨(n : ℤ) - b ^ 2, by linarith⟩
    obtain ⟨c, hc⟩ := (Int.even_pow.mp he).1
    rw [hc] at ht
    exact ⟨b, c, by linarith⟩
