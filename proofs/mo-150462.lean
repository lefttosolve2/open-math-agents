import OMAStatements.S_mo_150462
open OMA.S_mo_150462
theorem OMA.solution : type_of% @OMA.S_mo_150462.main := by
  intro L _ _ _ _ H _ hH
  exact ⟨LieModule.toEnd ℂ L L, lie_self, fun z x y => leibniz_lie z x y,
    fun h => LieAlgebra.IsSimple.non_abelian (R := ℂ) (L := L) ⟨LinearMap.congr_fun₂ h⟩⟩
