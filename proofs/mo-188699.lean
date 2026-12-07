import OMAStatements.S_mo_188699

-- Adapted from the Apache-2.0 open batch PR #185578 by xor2k.

theorem OMA.solution : type_of% @OMA.S_mo_188699.main := by
  intro G _ f hsurj
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  rcases hsurj σ with ⟨a, ha⟩
  rcases hsurj τ with ⟨b, hb⟩
  have hcomm : σ * τ = τ * σ := by
    rw [← ha, ← hb, ← map_mul, mul_comm, map_mul]
  have hne : σ * τ ≠ τ * σ := by decide
  exact hne hcomm
