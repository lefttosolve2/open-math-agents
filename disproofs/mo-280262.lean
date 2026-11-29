import OMAStatements.S_mo_280262

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_mo_280262

private lemma disproof_aux : ¬ (type_of% @OMA.S_mo_280262.main) := by
  intro hmain
  obtain ⟨L, _, _, ⟨e⟩⟩ := hmain ℚ PUnit
  letI : LieRing ℚ := LieRing.ofAssociativeRing
  letI : LieAlgebra ℚ ℚ := LieAlgebra.ofAssociativeAlgebra
  let z : L →ₗ⁅ℚ⁆ ℚ := 0
  let ε : UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] ℚ := UniversalEnvelopingAlgebra.lift ℚ z
  let φ : PUnit →ₐ[ℚ] ℚ := ε.comp e.symm.toAlgHom
  have h10 : (1 : ℚ) = 0 := by
    calc (1 : ℚ) = φ 1 := (map_one φ).symm
      _ = φ 0 := rfl
      _ = 0 := map_zero φ
  exact one_ne_zero h10

end OMA.S_mo_280262

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280262.main) := OMA.S_mo_280262.disproof_aux
