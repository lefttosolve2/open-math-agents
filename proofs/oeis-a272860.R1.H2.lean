import OMAReductions.R_oeis_a272860_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/reductions/oeis-a272860.R1.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_oeis_a272860_R1.H2 := by
  intro total first second left right _ one two
  exact (OMA.R_oeis_a272860_R1.unique_decomposition one two).1
