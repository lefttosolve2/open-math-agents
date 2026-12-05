import OMAStatements.S_arxiv_2401_04616
import Mathlib



theorem OMA.solution : type_of% @OMA.S_arxiv_2401_04616.main := by
  intro I _ G _ q a _ i
  have e1 : (0 : ℤ) - 1 = -1 := by norm_num
  have e2 : (0 : ℤ) + 1 = 1 := by norm_num
  have e3 : (-1 : ℤ) - 1 = -2 := by norm_num
  have e4 : (-1 : ℤ) + 1 = 0 := by norm_num
  have e5 : (-2 : ℤ) - 1 = -3 := by norm_num
  have e6 : (-2 : ℤ) + 1 = -1 := by norm_num
  have e7 : (-3 : ℤ) + 1 = -2 := by norm_num
  simp only [OMA.S_arxiv_2401_04616.y, OMA.S_arxiv_2401_04616.rootMonomial,
    OMA.S_arxiv_2401_04616.tildePsi, OMA.S_arxiv_2401_04616.simpleRoot,
    e1, e2, e3, e4, e5, e6, e7, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel
