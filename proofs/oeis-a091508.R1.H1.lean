import OMAReductions.R_oeis_a091508_R1

-- Step oeis-a091508.R1.H1: hypothesis H1 of reduction oeis-a091508.R1
-- Credit: @Neoriaquin

set_option maxRecDepth 10000 in
lemma lift_witness {n : ℕ}
    (h : ∃ j ∈ Finset.range 136, OMA.S_oeis_a091508.b n j = 1) :
    ∃ j : ℕ, OMA.S_oeis_a091508.b n j = 1 := by
  obtain ⟨j, -, hj⟩ := h
  exact ⟨j, hj⟩

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a091508_R1.H1 := by
  intro n hn h1
  interval_cases n <;> exact lift_witness (by decide)
