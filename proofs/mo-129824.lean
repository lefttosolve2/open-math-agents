import OMAStatements.S_mo_129824

open OMA.S_mo_129824

namespace OMA.P_mo_129824
end OMA.P_mo_129824

theorem OMA.solution : type_of% @OMA.S_mo_129824.main := by
  intro R _ S T hS hT n₀ n₁ n₁' n₂ h₁ h₂ h₁' h₂' x
  exact CategoryTheory.Abelian.Ext.comp_assoc hS.extClass x hT.extClass h₁ h₁' (by omega)
