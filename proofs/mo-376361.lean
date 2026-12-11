import OMAStatements.S_mo_376361

open OMA.S_mo_376361

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376361.main) := by
  intro h
  obtain ⟨a, b, ha, hb, ⟨e⟩⟩ := h (Fin 4 → ℚ) (Module.finrank_fin_fun ℚ)
  let i : QuaternionAlgebra ℚ a 0 b := ⟨0, 1, 0, 0⟩
  let j : QuaternionAlgebra ℚ a 0 b := ⟨0, 0, 1, 0⟩
  have hc : i * j = j * i := by
    apply e.symm.injective
    rw [map_mul, map_mul, mul_comm]
  have hk := congrArg QuaternionAlgebra.imK hc
  norm_num [i, j] at hk
