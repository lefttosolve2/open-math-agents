import OMAReductions.R_oeis_a131939_R1

-- Step oeis-a131939.R1.H1: hypothesis H1 of reduction oeis-a131939.R1
-- Credit: @58trgrgy2s-oss
-- For each gap n <= 20 an explicit pair of consecutive 3-almost-primes m, m+n (e.g. n = 20: m = 26353),
-- checked with the Nat.primeFactorsList simproc on m, m+n and every number in between.

theorem OMA.solution : OMA.R_oeis_a131939_R1.H1 := by
  intro n h1 h20
  interval_cases n
  · exact ⟨27, by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], fun j hj1 hj2 => by omega⟩
  · refine ⟨18, by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], ?_⟩
    intro j hj1 hj2
    interval_cases j <;> simp [OMA.S_oeis_a131939.IsThreeAlmostPrime]
  · refine ⟨63, by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], ?_⟩
    intro j hj1 hj2
    interval_cases j <;> simp [OMA.S_oeis_a131939.IsThreeAlmostPrime]
  · refine ⟨8, by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], ?_⟩
    intro j hj1 hj2
    interval_cases j <;> simp [OMA.S_oeis_a131939.IsThreeAlmostPrime]
  · refine ⟨45, by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], ?_⟩
    intro j hj1 hj2
    interval_cases j <;> simp [OMA.S_oeis_a131939.IsThreeAlmostPrime]
  · refine ⟨12, by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], ?_⟩
    intro j hj1 hj2
    interval_cases j <;> simp [OMA.S_oeis_a131939.IsThreeAlmostPrime]
  · refine ⟨20, by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], ?_⟩
    intro j hj1 hj2
    interval_cases j <;> simp [OMA.S_oeis_a131939.IsThreeAlmostPrime]
  · refine ⟨130, by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], ?_⟩
    intro j hj1 hj2
    interval_cases j <;> simp [OMA.S_oeis_a131939.IsThreeAlmostPrime]
  · refine ⟨138, by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], ?_⟩
    intro j hj1 hj2
    interval_cases j <;> simp [OMA.S_oeis_a131939.IsThreeAlmostPrime]
  · refine ⟨154, by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], ?_⟩
    intro j hj1 hj2
    interval_cases j <;> simp [OMA.S_oeis_a131939.IsThreeAlmostPrime]
  · refine ⟨52, by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], ?_⟩
    intro j hj1 hj2
    interval_cases j <;> simp [OMA.S_oeis_a131939.IsThreeAlmostPrime]
  · refine ⟨30, by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], ?_⟩
    intro j hj1 hj2
    interval_cases j <;> simp [OMA.S_oeis_a131939.IsThreeAlmostPrime]
  · refine ⟨561, by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], ?_⟩
    intro j hj1 hj2
    interval_cases j <;> simp [OMA.S_oeis_a131939.IsThreeAlmostPrime]
  · refine ⟨78, by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], ?_⟩
    intro j hj1 hj2
    interval_cases j <;> simp [OMA.S_oeis_a131939.IsThreeAlmostPrime]
  · refine ⟨1194, by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], ?_⟩
    intro j hj1 hj2
    interval_cases j <;> simp [OMA.S_oeis_a131939.IsThreeAlmostPrime]
  · refine ⟨1930, by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], ?_⟩
    intro j hj1 hj2
    interval_cases j <;> simp [OMA.S_oeis_a131939.IsThreeAlmostPrime]
  · refine ⟨4277, by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], ?_⟩
    intro j hj1 hj2
    interval_cases j <;> simp [OMA.S_oeis_a131939.IsThreeAlmostPrime]
  · refine ⟨292, by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], ?_⟩
    intro j hj1 hj2
    interval_cases j <;> simp [OMA.S_oeis_a131939.IsThreeAlmostPrime]
  · refine ⟨5343, by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], ?_⟩
    intro j hj1 hj2
    interval_cases j <;> simp [OMA.S_oeis_a131939.IsThreeAlmostPrime]
  · refine ⟨26353, by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], by simp [OMA.S_oeis_a131939.IsThreeAlmostPrime], ?_⟩
    intro j hj1 hj2
    interval_cases j <;> simp [OMA.S_oeis_a131939.IsThreeAlmostPrime]
