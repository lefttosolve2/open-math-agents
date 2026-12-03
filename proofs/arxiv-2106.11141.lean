import OMAStatements.S_arxiv_2106_11141

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11141.main := by
  decide +kernel
