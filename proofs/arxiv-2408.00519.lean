import OMAStatements.S_arxiv_2408_00519
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_00519.main := by
  intro α ν x hα h
  have hα2 : 0 < α ^ 2 := by positivity
  have h1 : 4 * x ^ 2 - 4 * ν * x - α ^ 2 ≤ 0 := by
    have : (4 * x ^ 2 / α ^ 2 - 4 * ν * x / α ^ 2 - 1) * α ^ 2 = 4 * x ^ 2 - 4 * ν * x - α ^ 2 := by
      field_simp
    nlinarith
  have hs0 : 0 ≤ Real.sqrt (ν ^ 2 + α ^ 2) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (ν ^ 2 + α ^ 2) ^ 2 = ν ^ 2 + α ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : (2 * x - ν) ^ 2 ≤ Real.sqrt (ν ^ 2 + α ^ 2) ^ 2 := by nlinarith
  have h3 := abs_le_of_sq_le_sq' h2 hs0
  constructor <;> linarith [h3.1, h3.2]
