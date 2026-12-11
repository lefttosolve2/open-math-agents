import OMAStatements.S_mo_448968

theorem OMA.solution : type_of% @OMA.S_mo_448968.main := fun K E L _ _ _ _ _ _ _ _ ⟨i⟩ x =>
  ⟨fun ⟨y, hy⟩ => (IsGalois.mem_range_algebraMap_iff_fixed x).2 fun a => i.injective ((hy (a.trans i)).trans (hy i).symm),
    fun ⟨k, e⟩ => ⟨algebraMap K L k, fun f => e ▸ f.commutes k⟩⟩
