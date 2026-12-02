import OMAStatements.S_mo_325756

theorem OMA.solution : type_of% @OMA.S_mo_325756.main := by
  intro K L M _ _ _ _ _ hL hM
  letI : IsAlgClosure K L := hL
  letI : IsAlgClosure K M := hM
  exact ⟨IsAlgClosure.equiv K L M⟩
