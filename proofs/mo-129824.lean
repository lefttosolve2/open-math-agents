import OMAStatements.S_mo_129824

open CategoryTheory Abelian

theorem OMA.solution : type_of% @OMA.S_mo_129824.main := by
  intro R _ S T hS hT n₀ n₁ n₁' n₂ h₁ h₂ h₁' h₂' x
  change ((hS.extClass.comp x h₁).comp hT.extClass h₂) =
    hS.extClass.comp (x.comp hT.extClass h₁') h₂'
  exact Ext.comp_assoc hS.extClass x hT.extClass h₁ h₁'
    ((congrArg (fun n : ℕ => n + 1) h₁).trans h₂)
