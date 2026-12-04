import OMAReductions.R_oeis_a084743_R1

-- Step oeis-a084743.R1.H1: hypothesis H1 of reduction oeis-a084743.R1
-- Credit: @lrhamill

theorem OMA.solution : OMA.R_oeis_a084743_R1.H1 := by
  intro n lower upper
  have hCases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hCases with rfl | rfl | rfl | rfl
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩

