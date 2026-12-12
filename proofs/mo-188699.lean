import OMAStatements.S_mo_188699

theorem OMA.solution : type_of% @OMA.S_mo_188699.main := by
  intro G _ f hsurj
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  obtain ⟨g, hg⟩ := hsurj σ
  obtain ⟨h, hh⟩ := hsurj τ
  have hcomm : σ * τ = τ * σ := by
    rw [← hg, ← hh, ← map_mul, mul_comm g h, map_mul]
  have h0 : (σ * τ) 0 = (τ * σ) 0 := congr_arg (fun e => e 0) hcomm
  revert h0; decide
