import OMAReductions.R_Erdos263_erdos_263_parts_i_R4

-- Step Erdos263.erdos_263.parts.i.R4.H2 (hypothesis H2 of reduction R4).
-- The reduction module already proves H2 as union_branch (it splits on the disjunction
-- of the two branches, reusing lcm_branch from R3 and bounded_branch from R2).

theorem OMA.solution : OMA.R_Erdos263_erdos_263_parts_i_R4.H2 :=
  OMA.R_Erdos263_erdos_263_parts_i_R4.union_branch
