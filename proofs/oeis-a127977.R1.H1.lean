import OMAReductions.R_oeis_a127977_R1

-- Step oeis-a127977.R1.H1: hypothesis H1 of reduction oeis-a127977.R1
-- Credit: @DataCraftsmanAU
-- Finite range: both prime counts are evaluated in the kernel for each n <= 40.

open OMA.S_oeis_a127977

theorem OMA.solution : OMA.R_oeis_a127977_R1.H1 := by
  intro n hn h5 h6
  interval_cases n
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact absurd rfl h5
  · exact absurd rfl h6
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
