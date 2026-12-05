import OMAStatements.S_arxiv_2401_04616

open OMA.S_arxiv_2401_04616

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_04616.main := by
  intro I _ G _ q a _ i
  unfold rootMonomial simpleRoot tildePsi y
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (-1 - 1 - 1 : ℤ) = -3 := by norm_num
  have h2 : (-1 - 1 + 1 : ℤ) = -1 := by norm_num
  have h3 : (-1 + 1 : ℤ) = 0 := by norm_num
  have h4 : (-1 - 1 : ℤ) = -2 := by norm_num
  have h5 : (-3 + 1 : ℤ) = -2 := by norm_num
  have h6 : (0 - 1 : ℤ) = -1 := by norm_num
  have h7 : (0 + 1 : ℤ) = 1 := by norm_num
  rw [h1, h2, h3, h4, h5, h6, h7]
  rw [two_nsmul]
  abel
