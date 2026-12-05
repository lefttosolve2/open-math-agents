import OMAReductions.R_oeis_a234808_R1

-- Step oeis-a234808.R1.H2: hypothesis H2 of reduction oeis-a234808.R1
-- Credit: @markgoho

theorem OMA.solution : OMA.R_oeis_a234808_R1.H2 := by
  rintro n (rfl | rfl)
  · exact ⟨by norm_num, fun ⟨k, hk0, hk, _⟩ => by omega⟩
  · refine ⟨by norm_num, ?_⟩
    rintro ⟨k, hk0, hk, h1, h2⟩
    interval_cases k <;> revert h1 h2 <;> decide
