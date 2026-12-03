import OMAStatements.S_arxiv_2405_19090

open OMA.S_arxiv_2405_19090

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19090.main := by
  intro k h s a b d ε hk hd hb
  rw [conformalWeight, unitarityThreshold, hb, hd]
  fin_cases ε <;> norm_num <;> field_simp [hk] <;> ring
