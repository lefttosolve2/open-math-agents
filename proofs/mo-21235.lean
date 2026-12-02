import OMAStatements.S_mo_21235

theorem OMA.solution : type_of% @OMA.S_mo_21235.main := by
  intro E H M _ _ _ _ _ I _
  refine ⟨inferInstance, fun x => ⟨?_, ?_, ?_⟩⟩
  · exact TangentBundle.trivializationAt_source (I := I) x
  · exact TangentBundle.trivializationAt_target (I := I) x
  · exact TangentBundle.trivializationAt_apply (I := I) x
