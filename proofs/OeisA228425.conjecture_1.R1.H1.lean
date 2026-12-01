import OMAReductions.R_OeisA228425_conjecture_1_R1

-- Step OeisA228425.conjecture_1.R1.H1: hypothesis H1 of reduction OeisA228425.conjecture_1.R1
-- Credit: @dogaozden (first proof); shorter proof: one admissible x makes the count positive,
-- and seventeen witnesses cover every n in 2..300.

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA228425_conjecture_1_R1.H1 := by
  intro n _ _
  suffices ∃ x ∈ [1, 2, 3, 5, 6, 7, 11, 12, 13, 19, 22, 29, 36, 43, 55, 85, 112],
      1 ≤ x ∧ x < n ∧ (x * (x + 1) / 2 + (n - x) ^ 2).Prime by
    obtain ⟨x, -, a, b, c⟩ := this
    exact Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨a, b⟩, c⟩⟩
  interval_cases n <;> norm_num
