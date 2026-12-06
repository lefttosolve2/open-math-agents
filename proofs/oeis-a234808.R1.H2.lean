import OMAReductions.R_oeis_a234808_R1

-- Step oeis-a234808.R1.H2
/-! `n = 1`: no `k` with `0 < k < 1`. `n = 8`: the seven cases `k = 1, …, 7` give
`k + φ(8 - k) = 7, 4, 7, 6, 7, 7, 8`, and whenever this is prime the complement `16 - 7 = 9` is not. -/

theorem OMA.solution : OMA.R_oeis_a234808_R1.H2 := by
  intro n hn
  rcases hn with rfl | rfl
  · exact ⟨by norm_num, fun ⟨k, hk0, hk1, _⟩ => by omega⟩
  · refine ⟨by norm_num, ?_⟩
    rintro ⟨k, hk0, hk8, h1, h2⟩
    interval_cases k <;> revert h1 h2 <;> decide
