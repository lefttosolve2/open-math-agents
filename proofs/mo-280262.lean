import OMAStatements.S_mo_280262

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280262.main) := by
  intro h
  obtain ⟨L, hL1, hL2, ⟨e⟩⟩ := h ℚ ℂ
  let _ := hL1
  let _ := hL2
  let _ : LieRing ℚ := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℚ ℚ := LieAlgebra.ofAssociativeAlgebra
  let ε : UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] ℚ :=
    UniversalEnvelopingAlgebra.lift ℚ (0 : L →ₗ⁅ℚ⁆ ℚ)
  let f : ℂ →ₐ[ℚ] ℚ := ε.comp e.symm.toAlgHom
  have hsq : (f Complex.I) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  linarith [sq_nonneg (f Complex.I)]
