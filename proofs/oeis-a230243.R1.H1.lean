import OMAReductions.R_oeis_a230243_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a230243_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ p ∈ [3, 5, 7, 11, 13, 17, 31, 53, 61, 103, 127, 151, 211, 571], _).imp fun _ h => h.2
  interval_cases n <;> norm_num

-- retrigger checker dispatch (comment only; prooflen unchanged)
