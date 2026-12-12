import OMAReductions.R_mo_382656_R1

-- Proof by @bigdegenenergy in reduction mo-382656.R1 (PR #256731).
-- Register the existing cancellation theorem as the solution of step H1.
theorem OMA.solution : OMA.R_mo_382656_R1.H1 := by
  exact OMA.R_mo_382656_R1.null_cone_cancellation
