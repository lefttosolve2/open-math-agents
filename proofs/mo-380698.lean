import OMAStatements.S_mo_380698

theorem OMA.solution : type_of% @OMA.S_mo_380698.main := by
  intro X _
  refine ⟨?_, ?_, ?_⟩
  · intro p
    cases p
    rfl
  · intro p
    constructor
    · intro h
      exact (congrArg Prod.fst h).symm
    · intro h
      exact Prod.ext h.symm h
  · refine ⟨{
      toFun := fun x => ⟨(x, x), rfl⟩
      invFun := fun p => p.val.1
      left_inv := fun _ => rfl
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }⟩
    · intro p
      apply Subtype.ext
      exact Prod.ext rfl p.property
    · exact (continuous_id.prodMk continuous_id).subtype_mk (fun _ => rfl)
    · exact continuous_fst.comp continuous_subtype_val
