import OMAReductions.R_oeis_a301743_R1

-- Step oeis-a301743.R1.H1: hypothesis H1 of reduction oeis-a301743.R1

theorem OMA.solution : OMA.R_oeis_a301743_R1.H1 := by
  obtain ⟨f, -, -, hf⟩ :=
    OMA.R_oeis_a301743_R1.exists_strictMono_valid_from_digit 1 (by omega) (by omega)
  exact ⟨f, hf⟩
