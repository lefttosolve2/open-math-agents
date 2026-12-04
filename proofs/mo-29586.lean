import OMAStatements.S_mo_29586

-- Problem: Complex Laplacians in spectral decompostions of graphs
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_29586.main := by
  exact fun V [Fintype V] [DecidableEq V] G [DecidableRel G.Adj] x =>
    SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable G
