import OMAStatements.S_mo_208743

-- Adapted from the Apache-2.0 open batch PR #185578 by xor2k.

theorem OMA.solution : type_of% @OMA.S_mo_208743.main := by
  have h := integral_gaussian_Ioi (1 : ℝ)
  simpa using h
