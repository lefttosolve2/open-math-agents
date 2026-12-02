import OMAReductions.R_oeis_a216539_R1

-- Step oeis-a216539.R1.H1: hypothesis H1 of reduction oeis-a216539.R1
-- Credit: @wufangsihan-bit
-- H1 := 37 ∈ NoAPPrimes 3

theorem OMA.solution : OMA.R_oeis_a216539_R1.H1 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨d, hd, hall⟩
  have h2 := hall 2 (by norm_num)
  have hle : d ≤ 17 := by
    have := h2.two_le
    omega
  interval_cases d <;> (have h1 := hall 1 (by norm_num); have h2 := hall 2 (by norm_num); first | exact absurd h1 (by decide) | exact absurd h2 (by decide))
