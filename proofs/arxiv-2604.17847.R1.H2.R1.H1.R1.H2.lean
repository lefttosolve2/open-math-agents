import OMAReductions.R_arxiv_2604_17847_R1_H2_R1_H1_R1

-- Step arxiv-2604.17847.R1.H2.R1.H1.R1.H2
/-! This is the lemma `stable_selected_iff` proved in the parent reduction `arxiv-2604.17847.R1.H2.R1`. -/

theorem OMA.solution : OMA.R_arxiv_2604_17847_R1_H2_R1_H1_R1.H2 := by
  intro q hq hl
  exact OMA.R_arxiv_2604_17847_R1_H2_R1.stable_selected_iff hq hl
