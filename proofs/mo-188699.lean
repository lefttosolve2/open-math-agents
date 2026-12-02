import OMAStatements.S_mo_188699

theorem OMA.solution : type_of% @OMA.S_mo_188699.main := by
  intro G _ f hf
  obtain ⟨a, ha⟩ := hf (Equiv.swap (0 : Fin 3) 1)
  obtain ⟨b, hb⟩ := hf (Equiv.swap (1 : Fin 3) 2)
  have hcomm :
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 =
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 := by
    rw [← ha, ← hb, ← map_mul, ← map_mul, mul_comm]
  have h0 := congrArg (fun σ => σ 0) hcomm
  revert h0
  decide
