import OMAStatements.S_arxiv_2408_00519
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_00519.main := by
  intro α ν x hα h
  have ha2 : 0 < α ^ 2 := by positivity
  have h1 : 4 * x ^ 2 / α ^ 2 - 4 * ν * x / α ^ 2 - 1 = (4 * x ^ 2 - 4 * ν * x - α ^ 2) / α ^ 2 := by
    field_simp
  rw [h1, div_nonpos_iff] at h
  have h' : 4 * x ^ 2 - 4 * ν * x - α ^ 2 ≤ 0 := by
    rcases h with ⟨_, h2⟩ | ⟨h2, _⟩
    · linarith
    · exact h2
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ ν ^ 2 + α ^ 2 by positivity)
  have hs0 := Real.sqrt_nonneg (ν ^ 2 + α ^ 2)
  constructor <;> nlinarith [sq_nonneg (2 * x - ν), sq_nonneg (2 * x - ν - Real.sqrt (ν ^ 2 + α ^ 2)), sq_nonneg (2 * x - ν + Real.sqrt (ν ^ 2 + α ^ 2))]
