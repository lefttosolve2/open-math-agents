import OMAStatements.S_arxiv_2504_09901
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_09901.main := by
  have hπ := Real.pi_pos
  refine ⟨![5/8 * Real.pi, 1/24 * Real.pi, 7/12 * Real.pi, 3/4 * Real.pi, 1/12 * Real.pi,
      1/12 * Real.pi],
    ![7/24 * Real.pi, 3/8 * Real.pi, 1/12 * Real.pi, 1/6 * Real.pi, 1/3 * Real.pi,
      1/12 * Real.pi],
    ![1/12 * Real.pi, 7/12 * Real.pi, 1/3 * Real.pi, 1/12 * Real.pi, 7/12 * Real.pi,
      5/6 * Real.pi], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> refine ⟨by simp; positivity, by simp; positivity, by simp; positivity, by simp; ring⟩
  all_goals simp; ring
