import OMAStatements.S_arxiv_2504_09901
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_09901.main := by
  have hpi := Real.pi_pos
  refine ⟨![19/48 * Real.pi, 11/48 * Real.pi, 1/6 * Real.pi, 1/3 * Real.pi, 3/8 * Real.pi, 1/8 * Real.pi],
    ![7/48 * Real.pi, 1/48 * Real.pi, 7/24 * Real.pi, 1/2 * Real.pi, 1/6 * Real.pi, 5/24 * Real.pi],
    ![11/24 * Real.pi, 3/4 * Real.pi, 13/24 * Real.pi, 1/6 * Real.pi, 11/24 * Real.pi, 2/3 * Real.pi],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> exact ⟨hpi, by linarith⟩
  all_goals
    simp
    linarith
