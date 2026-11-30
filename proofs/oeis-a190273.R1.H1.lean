import OMAReductions.R_oeis_a190273_R1
-- Step oeis-a190273.R1.H1: hypothesis H1 of reduction oeis-a190273.R1
-- Credit: @muhuuh

/-!
A finite check: for each prime `2 < p ≤ 300` explicit primes `p1 < p2` with
`p * p1 = p1 + p2 + 1`; the other values are not prime (all facts by `norm_num`).
-/

theorem OMA.solution : OMA.R_oeis_a190273_R1.H1 := by
  intro p hp hprime h2
  interval_cases p
  · exact ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 173, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 179, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨5, 359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 233, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 163, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 263, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 191, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨5, 509, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 211, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨11, 1187, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 223, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 389, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨19, 2621, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 443, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 449, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 311, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, 809, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 331, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, 859, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨23, 4093, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 379, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 383, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 587, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 593, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 419, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 443, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 677, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 683, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 463, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨11, 2617, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 479, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 499, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, 1279, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 523, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨23, 6163, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 809, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 827, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 839, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨2, 563, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, 1459, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
