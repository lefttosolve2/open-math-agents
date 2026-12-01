import OMAStatements.S_arxiv_2605_22706
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_22706.main := by
  rintro ⟨a, b, c, h⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp at h0 h1 h2 h3
  omega
