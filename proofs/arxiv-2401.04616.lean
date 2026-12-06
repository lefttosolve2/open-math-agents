import OMAStatements.S_arxiv_2401_04616

open OMA.S_arxiv_2401_04616

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_04616.main := by
  intro I _ G _ q a _ i
  simp only [simpleRoot, y, rootMonomial, tildePsi,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  norm_num
  abel
