import OMAStatements.S_mo_190770

theorem OMA.solution : type_of% @OMA.S_mo_190770.main := by
  have h3 : ∀ g h : Equiv.Perm (Fin 3), (g * h * g⁻¹ * h⁻¹) ^ 3 = 1 := by decide +kernel
  exact ⟨fun g h hc => by simpa [hc] using orderOf_dvd_of_pow_eq_one (h3 g h), by decide +kernel⟩
