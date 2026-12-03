import OMAStatements.S_arxiv_2401_04616
import Mathlib

open OMA.S_arxiv_2401_04616

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_04616.main := by
  intro I _ G _ q a _ i
  unfold rootMonomial simpleRoot tildePsi y
  norm_num only [Finset.sum_add_distrib, Finset.sum_sub_distrib] 
  abel
