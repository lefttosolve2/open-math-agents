import OMAReductions.R_oeis_a071234_R1

-- The witnesses of @hey-dmitri and @loopstudioapp can be checked directly.
theorem OMA.solution : OMA.R_oeis_a071234_R1.H1 := by
  intro n h
  interval_cases n <;> [use 11; use 3; use 5] <;> exact ⟨by decide, by decide, by decide⟩
