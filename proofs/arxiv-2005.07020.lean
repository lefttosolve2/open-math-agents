import OMAStatements.S_arxiv_2005_07020

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07020.main := by
  intro n a b r k _
  have h : 2 * OMA.S_arxiv_2005_07020.squares a b r k -
      7 * OMA.S_arxiv_2005_07020.twiceSize (OMA.S_arxiv_2005_07020.runners a b r k) = 28 := by
    fin_cases k <;>
      simp [OMA.S_arxiv_2005_07020.squares, OMA.S_arxiv_2005_07020.twiceSize,
        OMA.S_arxiv_2005_07020.runners, Fin.sum_univ_succ] <;> ring
  constructor <;> intro he <;> omega
