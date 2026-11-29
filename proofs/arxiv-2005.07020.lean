import OMAStatements.S_arxiv_2005_07020

open OMA.S_arxiv_2005_07020

private theorem size_identity (a b r : ℤ) (k : Fin 6) :
    7 * twiceSize (runners a b r k) + 28 = 2 * squares a b r k := by
  fin_cases k <;>
    norm_num [twiceSize, runners, squares, Fin.sum_univ_succ] <;>
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07020.main := by
  intro n a b r k _
  have h := size_identity a b r k
  constructor <;> intro hn <;> linarith
