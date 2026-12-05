import OMAStatements.S_oeis_a278342

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a278342.main := by
      first | decide | rfl | simp | norm_num | omega | aesop | tauto
